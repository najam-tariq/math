import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthOverlapGeometry

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- A convenient finite-family specialization of the ratio bound.
Larger families may instead use the nonuniform ratio lemma. -/
theorem TerminalSeedOrbit.suffix_of_uniform_gap {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    {b : ℝ} {p : Parameter} {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ} {z : Torus} {inv : Bool}
    (ho : TerminalSeedOrbit b p level size horizon split next z inv)
    (hs : TerminalSeedScheme b p level size horizon parent split next)
    (hwidth : ∀ a, (30*Fintype.card ι)*(size a+2) ≤ horizon a+1) :
    let t := thirdLegEnd next inv
    ∀ k ≤ t, 10*badSteps k (fun j => itineraryGood b p z inv (t-k+j)) ≤ k := by
  dsimp only
  let R := excursionRecovery size (itineraryOffset inv)
  let C := Fintype.card ι
  let d := 30*C
  have hC : 0 < C := Fintype.card_pos_iff.mpr ⟨⊥⟩
  have hd : 0 < d := by dsimp only [d]; omega
  have hRle (a : ι) : R a ≤ size a+2 := by
    unfold R excursionRecovery itineraryOffset
    cases inv <;> simp
  have hcost (a : ι) : d*R a≤horizon a+1 :=
    (Nat.mul_le_mul_left d (hRle a)).trans (hwidth a)
  have hD (a : ι) : 2*R a≤horizon a+1 :=
    (Nat.mul_le_mul_right (R a) (show 2≤d by dsimp only [d]; omega)).trans (hcost a)
  have hratio (a : ι) : (R a:ℝ)/((horizon a+1:ℕ):ℝ) ≤ 1/(d:ℝ) := by
    have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
    have hg : 0 < ((horizon a+1:ℕ):ℝ) := by exact_mod_cast (show 0 < horizon a+1 by omega)
    apply (div_le_div_iff₀ hg hdr).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast hcost a
  have hratioAll : (∑ a, (R a:ℝ)/((horizon a+1:ℕ):ℝ)) ≤ 1/30 := by
    refine (Finset.sum_le_sum (fun a _ => hratio a)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (C:ℝ)*(1/(d:ℝ))=1/30
    have hc : (C:ℝ)≠0 := by exact_mod_cast hC.ne'
    dsimp only [d]
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  exact ho.suffix_budget hs hD hratioAll

/-- Under the stronger first-scale horizon, all four actual fifth
suffix counts fit the finite-family threshold. -/
theorem fifthSeed_terminal_suffix_budget (b : ℝ) (p : Parameter)
    {M m n q r L H Q P : ℕ} (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1)
    (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (hc : FifthOverlapOrbitControl b p M m n q r L H Q P)
    (inv : Bool) (z : Torus)
    (hz : z∈(if inv then criticalBackwardSeed b p (fourthHigherCritical b p M m n q) r
                     else criticalForwardSeed b p (fourthHigherCritical b p M m n q) r)) :
    let t := thirdLegEnd r inv
    ∀ k ≤ t, 10*badSteps k (fun j => itineraryGood b p z inv (t-k+j)) ≤ k := by
  apply (hc.leg inv z hz).suffix_of_uniform_gap hc.scheme
  intro a
  rw [Fintype.card_fin]
  fin_cases a
  · exact hL
  · exact hH
  · exact hQ
  · exact hP

#print axioms TerminalSeedOrbit.suffix_of_uniform_gap
#print axioms fifthSeed_terminal_suffix_budget

end
end AutonomousStrange.BaseProjective
