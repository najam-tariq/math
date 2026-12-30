import NT.NetworkScience.SynchronizationScore.Operators

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Nonempty E]

/-- Orthogonal projection contractivity in squared norm, derived directly
from the incidence pairing instead of choosing a matrix inverse. -/
theorem poisson_gradient_contraction (tail head : E→V) (p : V→ℝ) (f : E→ℝ)
    (h : laplace tail head p=divFlow tail head f) :
    (∑ e,(drop tail head p e)^2)≤∑ e,(f e)^2 := by
  let x := drop tail head p
  let X := ∑ e,(x e)^2
  let F := ∑ e,(f e)^2
  have hX : 0≤X := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hF : 0≤F := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have HH := incidence_pairing tail head p x
  change (∑ v,p v*laplace tail head p v)=_ at HH
  rw [h,incidence_pairing] at HH
  have he : (∑ e,f e*x e)=X := by simpa [pow_two,X,x] using HH
  have hc : (∑ e,f e*x e)^2≤F*X :=
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset E) f x
  rw [he] at hc
  change X≤F
  rcases hX.eq_or_lt with hzero|hpos
  · rw [←hzero]
    exact hF
  · exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith only [hc])

theorem edgeMax_le_energy (f : E→ℝ) {bound : ℝ} (h : ∑ e,(f e)^2 ≤ bound) :
    edgeMax f≤Real.sqrt bound := by
  apply edgeMax_le
  intro e
  have he : (f e)^2≤∑ e',(f e')^2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ e)
  have hm := he.trans h
  exact abs_le_of_sq_le_sq (by simpa only [Real.sq_sqrt ((sq_nonneg _).trans hm)] using hm)
    (Real.sqrt_nonneg _)

theorem score_le_sqrt_edges (tail head : E→V) [Nonempty V] {ω : V→ℝ} {s : ℝ}
    (hs : HasScore tail head ω s) (hω : ∑ v,ω v=0)
    (h : Synchronized tail head ω) : s≤Real.sqrt (Fintype.card E:ℝ) := by
  obtain ⟨p,hp,hscore⟩ := hs
  obtain ⟨q,hq⟩ := synchronized_zero_sum h hω
  rw [hq] at hp
  have hc := poisson_gradient_contraction tail head p
    (fun e => Real.sin (drop tail head q e)) hp
  have hbound : (∑ e,(Real.sin (drop tail head q e))^2)≤Fintype.card E := by
    calc
      _ ≤ ∑ e : E,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        have h := Real.abs_sin_le_one (drop tail head q e)
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp
  rw [←hscore]
  exact edgeMax_le_energy _ (hc.trans hbound)

theorem sum_incident (tail head : E→V) (distinct : ∀ e, tail e≠head e) :
    (∑ v,(incident tail head v).card)=2*Fintype.card E := by
  unfold incident
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  trans (∑ _ : E, (2:ℕ))
  · apply Finset.sum_congr rfl
    intro e _
    have h (v : V) : (if tail e=v ∨ head e=v then (1:ℕ) else 0)=
        (if tail e=v then 1 else 0)+(if head e=v then 1 else 0) := by
      by_cases ht : tail e=v
      · have hh : head e≠v := fun he => distinct e (ht.trans he.symm)
        simp [ht,hh]
      · by_cases hh : head e=v <;> simp [ht,hh]
    simp_rw [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  · simp [Nat.mul_comm]

theorem degree_three_score_bound (tail head : E→V) [Nonempty V]
    (distinct : ∀ e, tail e≠head e) (degree : ∀ v,(incident tail head v).card≤3)
    {ω : V→ℝ} {s : ℝ} (hs : HasScore tail head ω s) (hω : ∑ v,ω v=0)
    (h : Synchronized tail head ω) : s≤Real.sqrt (3*(Fintype.card V:ℝ)/2) := by
  have hh : (∑ v,(incident tail head v).card)≤∑ _ : V,3 :=
    Finset.sum_le_sum fun v _ => degree v
  rw [sum_incident tail head distinct] at hh
  simp at hh
  have hf : (2:ℝ)*(Fintype.card E:ℝ)≤3*(Fintype.card V:ℝ) := by
    exact_mod_cast (show 2*Fintype.card E≤3*Fintype.card V by omega)
  exact (score_le_sqrt_edges tail head hs hω h).trans
    (Real.sqrt_le_sqrt (by linarith only [hf]))

#print axioms poisson_gradient_contraction
#print axioms degree_three_score_bound

end
end DCB
