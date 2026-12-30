import NT.GraphAlgorithms.FixedDegree.Subdivision

open Finset
open scoped BigOperators

namespace FixedDegree

namespace Path

noncomputable def capLeft (j : ℕ) : ℝ := if j = 0 then 2/3 else 1
noncomputable def capRight (j : ℕ) : ℝ := if j = 1000 then 2/3 else 1

theorem shift_sum (w : ℕ → ℝ) :
    (∑ j ∈ range 1000, w (j+1)) = (∑ j ∈ Ico 1 1000, w j) + w 1000 := by
  rw [← sum_Ico_succ_top (show 1 ≤ (1000 : ℕ) by decide),sum_Ico_eq_sum_range]
  change (∑ j ∈ range 1000, w (j+1)) = ∑ j ∈ range 1000, w (1+j)
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm]

theorem energy_upper (f : ℕ → ℝ) :
    energy f ≤ (4/3)*(f 0^2+f 1000^2) + 4*∑ j ∈ Ico 1 1000, f j^2 := by
  have hp (j : ℕ) (hj : j ∈ range 1000) :
      step f j^2 / resistance j ≤
        2*(capLeft j * f j^2 + capRight (j+1) * f (j+1)^2) := by
    have hspec := resistance_eq (mem_range.mp hj)
    have hsq : step f j^2 ≤ 2*(f j^2+f (j+1)^2) := by
      unfold step
      nlinarith only [sq_nonneg (f j + f (j+1))]
    by_cases h₀ : j = 0
    · subst j
      norm_num [capLeft,capRight] at hspec ⊢
      rw [hspec]
      linarith [sq_nonneg (f 1)]
    · by_cases h₁ : j = 999
      · subst j
        norm_num [capLeft,capRight] at hspec ⊢
        rw [hspec]
        linarith [sq_nonneg (f 999)]
      · have hn : j+1 ≠ 1000 := by omega
        simp [h₀,h₁,hn,capLeft,capRight] at hspec ⊢
        rw [hspec,div_one]
        exact hsq
  have hl : ∑ j ∈ Ico 1 1000, capLeft j * f j^2 =
      ∑ j ∈ Ico 1 1000, f j^2 := by
    apply sum_congr rfl
    intro j hj
    simp [capLeft,show j ≠ 0 by have := (mem_Ico.mp hj).1; omega]
  have hr : ∑ j ∈ Ico 1 1000, capRight j * f j^2 =
      ∑ j ∈ Ico 1 1000, f j^2 := by
    apply sum_congr rfl
    intro j hj
    simp [capRight,(mem_Ico.mp hj).2.ne]
  unfold energy
  calc
    _ ≤ _ := sum_le_sum hp
    _ = _ := by
      rw [← Finset.mul_sum,sum_add_distrib,← split_first (fun j => capLeft j * f j^2),
        shift_sum (fun j => capRight j * f j^2),hl,hr]
      norm_num [capLeft,capRight]
      ring

end Path

variable {V E : Type*} [Fintype V] [Fintype E]

theorem Network.energy_upper (G : Network V E) (hdeg : G.Cubic) (f : VertexOf V E → ℝ) :
    G.energy f ≤ 4 * sqNorm f := by
  unfold Network.energy
  have h (e : E) :
      Path.energy (G.path f e) ≤
        (4/3) * (f (.inl (G.tail e))^2 + f (.inl (G.head e))^2) +
          4 * ∑ j : Internal, f (.inr (e,j))^2 := by
    have hterm (j : Internal) : G.path f e j = f (.inr (e,j)) := by simp [Network.path]
    have he : ∑ j ∈ Ico 1 1000, G.path f e j ^ 2 =
        ∑ j : Internal, f (.inr (e,j))^2 := by
      rw [← sum_internal (fun j => G.path f e j ^ 2)]
      simp only [hterm]
    have hp := Path.energy_upper (G.path f e)
    rw [he] at hp
    simpa [Network.path] using hp
  calc
    _ ≤ _ := Finset.sum_le_sum fun e _ => h e
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,hdeg (fun i => f (.inl i)^2),
        sqNorm,Fintype.sum_sum_type,Fintype.sum_prod_type]
      ring

theorem Network.energy_shift (G : Network V E) (f : VertexOf V E → ℝ) (c : ℝ) :
    G.energy (fun i => f i-c) = G.energy f := by
  unfold Network.energy
  apply sum_congr rfl
  intro e _
  unfold Path.energy
  apply sum_congr rfl
  intro j _
  simp only [Path.step,Network.path]
  rw [sub_sub_sub_cancel_right]

/-- The exact unweighted clique quadratic form, also valid for a one-vertex clique. -/
noncomputable def cliqueForm {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ) * sqNorm f - (∑ i, f i)^2

theorem center_square {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    (Fintype.card α : ℝ) * sqNorm (fun i => f i-c) =
      cliqueForm f + ((∑ i, f i) - (Fintype.card α : ℝ)*c)^2 := by
  have hsq (x : α) : (f x-c)^2 = f x^2-2*c*f x+c^2 := by ring
  simp only [sqNorm,cliqueForm,hsq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul]
  ring

theorem Network.scaled_clique (G : Network V E) [Nonempty V] (hdeg : G.Cubic)
    (hgap : G.BaseGap) (f : VertexOf V E → ℝ) :
    cliqueForm f ≤ (8948000 : ℝ)*(Fintype.card (VertexOf V E) : ℝ)*G.energy f ∧
    (8948000 : ℝ)*(Fintype.card (VertexOf V E) : ℝ)*G.energy f ≤ 35792000 * cliqueForm f := by
  let W := VertexOf V E
  let n : ℝ := Fintype.card V
  let N : ℝ := Fintype.card W
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let c₀ : ℝ := (∑ i : V, f (.inl i))/n
  have h₀ : (∑ i : V, (f (.inl i) - c₀)) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    change _ - n*c₀ = 0
    dsimp [c₀]
    field_simp [hn.ne']
    ring
  have hL := G.weighted_gap hdeg hgap (fun i => f i-c₀) h₀
  rw [G.energy_shift] at hL
  have hl := mul_le_mul_of_nonneg_left hL hN.le
  rw [center_square] at hl
  have hsq := sq_nonneg ((∑ i : W, f i) - N*c₀)
  let c₁ : ℝ := (∑ i : W, f i)/N
  have he : ((∑ i : W, f i) - N*c₁) = 0 := by
    dsimp [c₁]
    field_simp [hN.ne']
    ring
  have hU := G.energy_upper hdeg (fun i => f i-c₁)
  rw [G.energy_shift] at hU
  have hu := mul_le_mul_of_nonneg_left hU (show 0 ≤ (8948000 : ℝ)*N by positivity)
  have hu' : (8948000 : ℝ)*N*G.energy f ≤ 35792000*(N * sqNorm (fun i => f i-c₁)) := by
    convert hu using 1 <;> ring
  rw [center_square, he, zero_pow (by decide : 2 ≠ 0), add_zero] at hu'
  constructor
  · change cliqueForm f ≤ (8948000 : ℝ)*N*G.energy f
    nlinarith only [hl,hsq]
  · exact hu'

noncomputable def ramanujanBound (d : ℝ) : ℝ :=
  (d + 2*Real.sqrt (d-1))/(d - 2*Real.sqrt (d-1))

theorem strict_ratio :
    (35792000 : ℝ) < ramanujanBound (6000/2999) := by
  let d : ℝ := 6000/2999
  let s : ℝ := Real.sqrt (d-1)
  have hd : 2 < d := by norm_num [d]
  have hsq : s^2 = d-1 := Real.sq_sqrt (by linarith)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 1 < s := by nlinarith only [hsq,hd,hs₀,sq_nonneg (s-1)]
  have hpos : 0 < d-2*s := by
    have he : d-2*s = (s-1)^2 := by nlinarith only [hsq]
    rw [he]
    exact sq_pos_of_pos (by linarith)
  have hiden : ramanujanBound d = (s+1)^4 / (d-2)^2 := by
    change (d+2*s)/(d-2*s) = _
    have hp : 0 < d-2 := sub_pos.mpr hd
    have hs' : (s+1)^2 = d+2*s := by nlinarith only [hsq]
    have hd' : (d-2)^2 = (d+2*s)*(d-2*s) := by nlinarith only [hsq]
    calc
      _ = (d+2*s)^2 / (d-2)^2 := by
        rw [hd']
        have hdp : 0 < d+2*s := by linarith
        field_simp [hpos.ne',hdp.ne']
      _ = _ := by rw [← hs']; ring
  change (35792000 : ℝ) < ramanujanBound d
  rw [hiden,lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hd))]
  have h4 : (2 : ℝ)^4 < (s+1)^4 := by
    exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have hnum : (35792000 : ℝ)*(d-2)^2 < (2 : ℝ)^4 := by norm_num [d]
  exact hnum.trans h4

#print axioms Network.scaled_clique
#print axioms strict_ratio

end FixedDegree
