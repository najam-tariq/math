import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthOverlapGeometry
import NT.DynamicalSystems.AutonomousAttractor.TerminalSuffixExcursions

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- The three terminal gaps give a separate one-tenth bad-step
budget on every final segment of either actual fourth seed leg. -/
theorem fourthSeed_terminal_suffix_budget (b : ℝ) (p : Parameter) (hb : 0 < b)
    {M m n q L H Q : ℕ} (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1)
    (hQ : 120*(n+2) ≤ Q+1) (hc : FourthOverlapOrbitControl b p M m n q L H Q)
    (inverse : Bool) (z : Torus)
    (hz : z∈(if inverse then criticalBackwardSeed b p (thirdHigherCritical b p M m n) q
                        else criticalForwardSeed b p (thirdHigherCritical b p M m n) q)) :
    let t := thirdLegEnd q inverse
    ∀ k ≤ t, 10*badSteps k (fun j => itineraryGood b p z inverse (t-k+j)) ≤ k := by
  dsimp only
  let t := thirdLegEnd q inverse
  let mark := fourthLegMark b p M m z inverse
  let S := fourthLegSize M m n
  let C := fourthLegRegion b p M m
  let R := excursionRecovery S (itineraryOffset inverse)
  let D (a : Fin 3) := fourthLegHorizon L H Q a+1
  have hR (a : Fin 3) : 0 < R a := by unfold R excursionRecovery; omega
  have hRle (a : Fin 3) : R a ≤ S a+2 := by
    unfold R excursionRecovery itineraryOffset
    cases inverse <;> simp
  have hD (a : Fin 3) : 2*R a ≤ D a := by
    have hr := hRle a
    fin_cases a
    · change R 0 ≤ M+2 at hr
      change 2*R 0 ≤ L+1
      omega
    · change R 1 ≤ m+2 at hr
      change 2*R 1 ≤ H+1
      omega
    · change R 2 ≤ n+2 at hr
      change 2*R 2 ≤ Q+1
      omega
  have hratio_le (a : Fin 3) (c : ℕ) (hp : 0 < c) (hcD : c*(S a+2) ≤ D a) :
      (R a:ℝ)/(D a:ℝ) ≤ 1/(c:ℝ) := by
    have hh := (Nat.mul_le_mul_left c (hRle a)).trans hcD
    have hd : 0 < D a := by unfold D; positivity
    have hcp : 0 < (c:ℝ) := by exact_mod_cast hp
    have hdp : 0 < (D a:ℝ) := by exact_mod_cast hd
    apply (div_le_div_iff₀ hdp hcp).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast hh
  have hA := hratio_le 0 80 (by decide) hL
  have hB := hratio_le 1 120 (by decide) hH
  have hC := hratio_le 2 120 (by decide) hQ
  have hratio : (∑ a, (R a:ℝ)/(D a:ℝ)) ≤ 1/30 := by
    rw [Fin.sum_univ_three]
    linarith only [hA,hB,hC]
  have hN := fourthLegRegion_noShortReturn b p hb hc.earlier.earlier.initialLong hc.separations
  have hsep (a : Fin 3) (i j : ℕ) (hij : i < j) (_ : j < t) (hi : mark a i) (hj : mark a j) :
      i+D a ≤ j := markedPhase_spaced p z inverse (C a) (fourthLegHorizon L H Q a)
    (hN a) hij (fourthLegMark_mem b p M m z inverse a i hi) (fourthLegMark_mem b p M m z inverse a j hj)
  have sch := hc.leg inverse z hz
  intro k hk
  exact terminal_suffix_family_budget mark R D (itineraryGood b p z inverse) t k hk
    hR hD hratio hsep sch.2.2.2.2.1 sch.2.2.1

#print axioms fourthSeed_terminal_suffix_budget

end
end AutonomousStrange.BaseProjective
