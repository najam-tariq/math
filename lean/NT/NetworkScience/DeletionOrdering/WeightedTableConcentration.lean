import NT.NetworkScience.DeletionOrdering.WeightedEntropyExpansion

open Finset Filter Set
open scoped BigOperators Classical Topology

namespace Newman
noncomputable section
namespace Match

open TableEntropy

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]

def weightedTableProbability (color : A→I) (E : I→I→ℝ) (P : (I→I→ℕ)→Prop) : ℝ :=
  (∑ M ∈ (feasibleTables color).filter P, unnormalizedTableMass color E M) /
    ∑ M ∈ feasibleTables color, unnormalizedTableMass color E M

lemma weightedTableProbability_eq_matching (color : A→I) (E : I→I→ℝ)
    (hs : ∀ i j,E i j=E j i) (hp : ∀ i j,0 ≤ E i j)
    (P : (I→I→ℕ)→Prop) :
    weightedTableProbability color E P =
      (∑ p ∈ (Finset.univ : Finset (Bare A)).filter (fun p => P (incidenceTable color p)), edgeWeight color E p) /
      ∑ p, edgeWeight color E p := by
  unfold weightedTableProbability
  rw [eq29_total_weight color E hs hp]
  congr 1
  rw [Finset.sum_filter,Finset.sum_filter]
  have hh := eq29_table_decomposition color E hs hp
    (fun p => if P (incidenceTable color p) then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro M _
  have ht (p : Bare A) (h : p ∈ Finset.univ.filter (fun p => incidenceTable color p=M)) :
      (if P (incidenceTable color p) then (1:ℝ) else 0)=(if P M then (1:ℝ) else 0) := by
    rw [(Finset.mem_filter.mp h).2]
  rw [Finset.sum_congr rfl ht,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    Fintype.card_congr (conditionedTableEquiv color M)]
  unfold unnormalizedTableMass
  split_ifs <;> ring
  simp only [unnormalizedTableMass,mul_comm]

lemma feasible_nonempty (color : A→I) {M : I→I→ℕ} (h : M ∈ feasibleTables color) :
    Nonempty (Full color M) := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  exact ⟨conditionedTableEquiv color M ⟨p,he⟩⟩

lemma feasible_of_full (color : A→I) {M : I→I→ℕ} (p : Full color M) :
    M ∈ feasibleTables color :=
  let q := (conditionedTableEquiv color M).symm p
  Finset.mem_image.mpr ⟨q.1,Finset.mem_univ _,q.2⟩

lemma tableMass_nonneg (color : A→I) (E : I→I→ℝ) (M : I→I→ℕ) :
    0 ≤ unnormalizedTableMass color E M :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun z _ => pow_nonneg (Real.sqrt_nonneg _) _)

lemma tableMass_pos (color : A→I) (E : I→I→ℝ) (M : I→I→ℕ) (he : ∀ i j,0<E i j)
    (p : Full color M) : 0<unnormalizedTableMass color E M := by
  letI : Nonempty (Full color M) := ⟨p⟩
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Finset.prod_pos fun z _ => pow_pos (Real.sqrt_pos.mpr (he _ _)) _)

lemma normalized_sum (color : A→I) (M : I→I→ℕ) (p : Full color M) (hN : 0<Fintype.card A) :
    ∑ z, normalizedIncidence M (Fintype.card A) z=1 := by
  unfold normalizedIncidence
  rw [← Finset.sum_div]
  have h : (∑ z : I×I,(M z.1 z.2:ℝ))=(Fintype.card A:ℝ) := by exact_mod_cast sum_table_card color M p
  rw [h,div_self (Nat.cast_ne_zero.mpr hN.ne')]

lemma normalized_range (color : A→I) (M : I→I→ℕ) (p : Full color M) (hN : 0<Fintype.card A) :
    normalizedIncidence M (Fintype.card A) ∈ Icc (0:I×I→ℝ) 1 := by
  constructor
  · intro z
    change 0 ≤ (M z.1 z.2:ℝ)/(Fintype.card A:ℝ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro z
    change (M z.1 z.2:ℝ)/(Fintype.card A:ℝ) ≤ 1
    apply (div_le_one (Nat.cast_pos.mpr hN)).2
    rw [← p.2.counts]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)

lemma weightedTableProbability_nonneg (color : A→I) (E : I→I→ℝ) (P : (I→I→ℕ)→Prop) :
    0 ≤ weightedTableProbability color E P :=
  div_nonneg (Finset.sum_nonneg fun M _ => tableMass_nonneg color E M)
    (Finset.sum_nonneg fun M _ => tableMass_nonneg color E M)

/-- Uniform finite tail bound relative to any exact feasible reference
table. The exponential rate comes from the relative-entropy gap;
the factor out front is only polynomial in the number of stubs. -/
theorem weighted_far_bound_entropy (color : A→I) (E : I→I→ℝ) (he : ∀ i j,0<E i j)
    (M₀ : I→I→ℕ) (p₀ : Full color M₀) (hN : 0<Fintype.card A)
    (hMass : (∑ z : I×I,E z.1 z.2)=1)
    {ε δ γ B : ℝ}
    (href : relativeEntropy (normalizedIncidence M₀ (Fintype.card A)) (fun z => E z.1 z.2)≤γ)
    (hgap : ∀ x : I×I→ℝ, x ∈ Icc (0:I×I→ℝ) 1 → (∑ z,x z)=∑ z : I×I,E z.1 z.2 →
      ε ≤ ‖x-(fun z => E z.1 z.2)‖ → δ ≤ relativeEntropy x (fun z => E z.1 z.2))
    (hB : ∀ M, Full color M → |tableRemainder M| ≤ B) :
    weightedTableProbability color E
      (fun M => ε ≤ ‖normalizedIncidence M (Fintype.card A)-(fun z => E z.1 z.2)‖) ≤ ((Fintype.card A+1:ℕ):ℝ)^(Fintype.card (I×I))*Real.exp (-(Fintype.card A:ℝ)*(δ-γ)/2+B) := by
  let S := feasibleTables color
  let P (M : I→I→ℕ) := ε ≤ ‖normalizedIncidence M (Fintype.card A)-(fun z => E z.1 z.2)‖
  let w := unnormalizedTableMass color E
  let N := Fintype.card A
  let E' (z : I×I) := E z.1 z.2
  let u := Real.exp (-(N:ℝ)*(δ-γ)/2+B)
  have h₀ : 0<w M₀ := tableMass_pos color E M₀ he p₀
  have hmass : (∑ z,E' z)=1 := hMass
  have hKL₀ : relativeEntropy (normalizedIncidence M₀ N) E'≤γ := href
  have hratio (M : I→I→ℕ) (hM : M ∈ S.filter P) : w M/w M₀ ≤ u := by
    let p : Full color M := Classical.choice (feasible_nonempty color (Finset.mem_filter.mp hM).1)
    have hpos : 0<w M := tableMass_pos color E M he p
    have hKL := hgap (normalizedIncidence M N) (normalized_range color M p hN)
      ((normalized_sum color M p hN).trans hmass.symm) (Finset.mem_filter.mp hM).2
    have hExp := weighted_entropy_expansion color E M he p hN
    have hExp₀ := weighted_entropy_expansion color E M₀ he p₀ hN
    change 2*Real.log (w M)=_ at hExp
    change 2*Real.log (w M₀)=2*rowLog color-factorialMain N -
      (N:ℝ)*relativeEntropy (normalizedIncidence M₀ N) E'-tableRemainder M₀ at hExp₀
    have hRef := mul_le_mul_of_nonneg_left hKL₀ (Nat.cast_nonneg (α := ℝ) N)
    have hd := mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg (α := ℝ) N)
    have hb := (abs_le.mp (hB M p)).1
    have hb₀ := (abs_le.mp (hB M₀ p₀)).2
    have hl : Real.log (w M)-Real.log (w M₀) ≤ -(N:ℝ)*(δ-γ)/2+B := by
      change 2*Real.log (w M)=2*rowLog color-factorialMain N -
        (N:ℝ)*relativeEntropy (normalizedIncidence M N) E'-tableRemainder M at hExp
      linarith only [hExp,hExp₀,hd,hRef,hb,hb₀]
    rw [← Real.log_div hpos.ne' h₀.ne'] at hl
    have hh := Real.exp_le_exp.mpr hl
    simpa only [Real.exp_log (div_pos hpos h₀)] using hh
  change (∑ M ∈ S.filter P,w M)/(∑ M ∈ S,w M) ≤ _
  have hsum : w M₀ ≤ ∑ M ∈ S,w M :=
    Finset.single_le_sum (fun M _ => tableMass_nonneg color E M) (feasible_of_full color p₀)
  have hnum : 0 ≤ ∑ M ∈ S.filter P,w M :=
    Finset.sum_nonneg fun M _ => tableMass_nonneg color E M
  calc
    _ ≤ (∑ M ∈ S.filter P,w M)/w M₀ := div_le_div_of_nonneg_left hnum h₀ hsum
    _ ≤ ∑ _M ∈ S.filter P,u := by rw [Finset.sum_div]; exact Finset.sum_le_sum hratio
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast (Finset.card_filter_le _ _).trans (feasibleTables_card_le color)

/-- Finite tail bound at a compatible exact reference table. -/
theorem weighted_far_bound (color : A→I) (E : I→I→ℝ) (he : ∀ i j,0<E i j)
    (M₀ : I→I→ℕ) (p₀ : Full color M₀) (hN : 0<Fintype.card A)
    (href : normalizedIncidence M₀ (Fintype.card A)=(fun z => E z.1 z.2))
    {ε δ B : ℝ}
    (hgap : ∀ x : I×I→ℝ, x ∈ Icc (0:I×I→ℝ) 1 → (∑ z,x z)=∑ z : I×I,E z.1 z.2 →
      ε ≤ ‖x-(fun z => E z.1 z.2)‖ → δ ≤ relativeEntropy x (fun z => E z.1 z.2))
    (hB : ∀ M, Full color M → |tableRemainder M| ≤ B) :
    weightedTableProbability color E
      (fun M => ε ≤ ‖normalizedIncidence M (Fintype.card A)-(fun z => E z.1 z.2)‖) ≤
      ((Fintype.card A+1:ℕ):ℝ)^(Fintype.card (I×I))*Real.exp (-(Fintype.card A:ℝ)*δ/2+B) := by
  have hMass : (∑ z : I×I,E z.1 z.2)=1 := href ▸ normalized_sum color M₀ p₀ hN
  have hRef : relativeEntropy (normalizedIncidence M₀ (Fintype.card A)) (fun z => E z.1 z.2)≤0 := by
    rw [href]
    have hz (z : I×I) : E z.1 z.2*Real.log (E z.1 z.2/E z.1 z.2)=0 := by
      rw [div_self (he z.1 z.2).ne',Real.log_one,mul_zero]
    simp [relativeEntropy,hz]
  simpa only [sub_zero] using weighted_far_bound_entropy color E he M₀ p₀ hN hMass hRef hgap hB

/-- The Eq. (29) weighted matching table concentrates whenever a
sequence of feasible reference tables approaches the strictly positive
target. The reference need only be feasible eventually. -/
theorem weighted_tables_concentrate_nearby
    {A : ℕ→Type*} [∀ n, Fintype (A n)] (color : ∀ n,A n→I) (E : I→I→ℝ)
    (he : ∀ i j,0<E i j) (hMass : (∑ z : I×I,E z.1 z.2)=1)
    (M₀ : ℕ→I→I→ℕ) (hp₀ : ∀ᶠ n in atTop, Nonempty (Full (color n) (M₀ n)))
    (href : Tendsto (fun n => normalizedIncidence (M₀ n) (Fintype.card (A n)))
      atTop (𝓝 (fun z => E z.1 z.2)))
    (hN : Tendsto (fun n => (Fintype.card (A n):ℝ)) atTop atTop) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => weightedTableProbability (color n) E
      (fun M => ε ≤ ‖normalizedIncidence M (Fintype.card (A n))-(fun z => E z.1 z.2)‖))
      atTop (𝓝 0) := by
  let N (n : ℕ) := (Fintype.card (A n):ℝ)
  let K := (Fintype.card (I×I):ℝ)
  let L := 2*((Fintype.card I:ℝ)+(Fintype.card (Upper I):ℝ))
  have hL : 0 ≤ L := by positivity
  have hK : 0 ≤ K := by positivity
  obtain ⟨g,hg,hgap⟩ := entropy_gap (fun z : I×I => E z.1 z.2) (fun z => he z.1 z.2) ε hε
  let δ := g/2
  have hδ : 0<δ := half_pos hg
  have hcore : Tendsto (fun n => entropyCore (normalizedIncidence (M₀ n) (Fintype.card (A n)))
      (fun z : I×I => E z.1 z.2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,entropyCore,phi_self,Finset.sum_const_zero] using
      ((continuous_entropyCore (fun z : I×I => E z.1 z.2)).continuousAt.tendsto.comp href)
  have hsmall : ∀ᶠ n in atTop, entropyCore (normalizedIncidence (M₀ n) (Fintype.card (A n)))
      (fun z : I×I => E z.1 z.2) < δ :=
    hcore.eventually (gt_mem_nhds hδ)
  obtain ⟨C,hC,hfact⟩ := factorialError_uniform
  let B (n : ℕ) := L*(C+Real.log (2*(N n+1))/2)
  let h (n : ℕ) := Real.exp (L*C-N n*δ/4)
  have hh : Tendsto h atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(N n*(δ/4))) atTop atBot :=
      (tendsto_neg_atTop_atBot (G := ℝ)).comp
        (hN.atTop_mul_const (show 0<δ/4 by positivity))
    have h' := hneg.atBot_add (tendsto_const_nhds (x := L*C))
    exact (Real.tendsto_exp_atBot.comp h').congr' (Eventually.of_forall fun n =>
      congrArg Real.exp (by change -(N n*(δ/4))+L*C=L*C-N n*δ/4; ring))
  refine squeeze_zero' (Eventually.of_forall fun n => weightedTableProbability_nonneg _ _ _) ?_ hh
  have h2n : Tendsto (fun n => 2*(N n+1)) atTop atTop :=
    (hN.atTop_add (tendsto_const_nhds (x := (1:ℝ)))).const_mul_atTop (by norm_num)
  let η := δ/(16*(K+L/2+1))
  have hη : 0<η := div_pos hδ (by linarith)
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto h2n).def hη
  filter_upwards [hlog,hN.eventually (eventually_ge_atTop (1:ℝ)),hp₀,hsmall] with n hlogn hnn hp₀n hsmalln
  let p₀ := Classical.choice hp₀n
  have hnPos : 0<Fintype.card (A n) := Nat.cast_pos.mp (zero_lt_one.trans_le hnn)
  have hb (M : I→I→ℕ) (p : Full (color n) M) : |tableRemainder M| ≤ B n := by
    unfold tableRemainder
    refine (abs_add_le _ _).trans ?_
    have hcap (i j : I) : M i j ≤ Fintype.card (A n) := by
      rw [← p.2.counts]; exact Finset.card_le_univ _
    have hdiag : |∑ i,factorialError (M i i/2)| ≤ (Fintype.card I:ℝ)*(C+Real.log (2*(N n+1))/2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset I))
          (fun i _ => hfact _ _ ((Nat.div_le_self _ _).trans (hcap i i))))
    have hoff : |∑ z : Upper I,factorialError (M z.1.1 z.1.2)| ≤ (Fintype.card (Upper I):ℝ)*(C+Real.log (2*(N n+1))/2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Upper I))) (fun z _ => hfact _ _ (hcap _ _)))
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    dsimp [B,L]
    linarith only [hdiag,hoff]
  have hRef : relativeEntropy (normalizedIncidence (M₀ n) (Fintype.card (A n)))
      (fun z : I×I => E z.1 z.2) ≤ δ := by
    rw [relativeEntropy_eq_core _ _ (fun z => he z.1 z.2) ((normalized_sum (color n) (M₀ n) p₀ hnPos).trans hMass.symm)]
    exact hsmalln.le
  have hFar := weighted_far_bound_entropy (color n) E he (M₀ n) p₀ hnPos hMass hRef hgap hb
  have hgd : g-δ=δ := by dsimp [δ]; ring
  rw [hgd] at hFar
  refine hFar.trans ?_
  have hln₂ : Real.log (2*(N n+1)) ≤ 4*η*N n := by
    change ‖Real.log (2*(N n+1))‖ ≤ η*‖(2*(N n+1):ℝ)‖ at hlogn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (2*(N n+1):ℝ))] at hlogn
    have he := mul_le_mul_of_nonneg_left (show 2*(N n+1) ≤ 4*N n by linarith) hη.le
    have hi := (le_abs_self _).trans (hlogn.trans he)
    linarith only [hi]
  have hln₁ : Real.log (N n+1) ≤ Real.log (2*(N n+1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hcoef : (K+L/2)*(4*η) ≤ δ/4 := by
    unfold η
    have hh : 0 < 16*(K+L/2+1) := by linarith
    have hh' : 0<4*(K+L/2+1) := by linarith
    have heq : (K+L/2)*(4*(δ/(16*(K+L/2+1)))) = (δ*(K+L/2))/(4*(K+L/2+1)) := by
      field_simp <;> ring
    rw [heq]
    apply (div_le_iff₀ hh').2
    nlinarith only [hδ.le]
  have hbnd : K*Real.log (N n+1)+B n ≤ L*C+δ*N n/4 := by
    have h₁ := mul_le_mul_of_nonneg_left hln₁ hK
    have h₂ := mul_le_mul_of_nonneg_left hln₂ (show 0 ≤ K+L/2 by linarith)
    have h₃ := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ N n by linarith)
    dsimp [B]
    linarith only [h₁,h₂,h₃]
  change ((Fintype.card (A n)+1:ℕ):ℝ)^(Fintype.card (I×I))*
      Real.exp (-(N n)*δ/2+B n) ≤ Real.exp (L*C-N n*δ/4)
  rw [Nat.cast_add,Nat.cast_one]
  change (N n+1)^(Fintype.card (I×I))*Real.exp (-(N n)*δ/2+B n) ≤ _
  have hPow : (N n+1)^(Fintype.card (I×I))=Real.exp (K*Real.log (N n+1)) := by
    rw [Real.exp_nat_mul,Real.exp_log (show 0<N n+1 by linarith)]
  rw [hPow,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- The log inside the power is the original population logarithm.
  simp only [Real.log_exp] at *
  change K*Real.log (N n+1)+(-(N n)*δ/2+B n) ≤ _
  linarith only [hbnd]

/-- Exact compatible reference tables are the constant-limit case. -/
theorem weighted_tables_concentrate
    {A : ℕ→Type*} [∀ n, Fintype (A n)] (color : ∀ n,A n→I) (E : I→I→ℝ)
    (he : ∀ i j,0<E i j) (M₀ : ℕ→I→I→ℕ) (p₀ : ∀ n,Full (color n) (M₀ n))
    (href : ∀ n, normalizedIncidence (M₀ n) (Fintype.card (A n))=(fun z => E z.1 z.2))
    (hN : Tendsto (fun n => (Fintype.card (A n):ℝ)) atTop atTop) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => weightedTableProbability (color n) E
      (fun M => ε ≤ ‖normalizedIncidence M (Fintype.card (A n))-(fun z => E z.1 z.2)‖))
      atTop (𝓝 0) := by
  have hBig := hN.eventually (eventually_ge_atTop (1:ℝ))
  obtain ⟨n,hn⟩ := hBig.exists
  have hnPos : 0<Fintype.card (A n) := Nat.cast_pos.mp (zero_lt_one.trans_le hn)
  have hMass := normalized_sum (color n) (M₀ n) (p₀ n) hnPos
  rw [href n] at hMass
  exact weighted_tables_concentrate_nearby color E he hMass M₀
    (Eventually.of_forall fun n => ⟨p₀ n⟩)
    (tendsto_const_nhds.congr (fun n => (href n).symm)) hN hε

#print axioms weighted_far_bound_entropy
#print axioms weighted_far_bound
#print axioms weighted_tables_concentrate_nearby
#print axioms weighted_tables_concentrate

end Match
end
end Newman
