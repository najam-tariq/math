import NT.MultilinearAlgebra.RealEigenvectors.Approximation
import NT.MultilinearAlgebra.RealEigenvectors.ApproximationInput
import NT.MultilinearAlgebra.RealEigenvectors.GeometricBounds

open MvPolynomial Filter Set
open scoped BigOperators Topology

namespace Qi.RealConstruction

theorem smooth_mvEval {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    ContDiff ℝ ⊤ (fun z : ι → ℝ => eval z p) := by
  classical
  rw [show (fun z : ι → ℝ => eval z p) =
      fun z => ∑ s ∈ p.support, p.coeff s*∏ j ∈ s.support, z j^s j from
      funext fun z => MvPolynomial.eval_eq z p]
  apply ContDiff.sum
  intro s _
  apply contDiff_const.mul
  generalize s.support = S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1:ℝ)))
  | insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((contDiff_apply ℝ ℝ j).pow _).mul ih

/-- Uniform C² convergence on the exact large chart box, before weighting
and adding the homogenized numerators from different charts. The arbitrary
fixed factor m^p covers the polynomial losses in the gluing step. -/
theorem chartTrunc_uniform_c2 {ι : Type*} [Fintype ι] (U V : MvPolynomial ι ℝ)
    (hV : ∀ z : ι → ℝ, 1 ≤ eval z V) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℝ, (∀ j, |z j| ≤ 2) → ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k
        (fun y => eval y U/eval y V-eval y (chartTrunc U V m)) z‖ < ε := by
  let f := fun z : ι → ℝ => eval z U/eval z V
  let b := fun z : ι → ℝ => 1-eval z V/majorant V
  let S := Metric.closedBall (0 : ι → ℝ) 2
  let ρ : ℝ := max (1/2) (1-1/majorant V)
  have hρp : 0 < ρ := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_left _ _)
  have hρl : ρ < 1 := max_lt (by norm_num) (sub_lt_self _ (div_pos zero_lt_one (majorant_pos _)))
  have hden (z : ι → ℝ) : eval z V ≠ 0 := (zero_lt_one.trans_le (hV z)).ne'
  have hf : ContDiff ℝ 2 f :=
    ((smooth_mvEval U).div (smooth_mvEval V) hden).of_le le_top
  have hb : ContDiff ℝ 2 b := by
    dsimp [b]
    exact contDiff_const.sub (((smooth_mvEval V).of_le le_top).div
      contDiff_const fun _ => (majorant_pos V).ne')
  have hS : IsCompact S := isCompact_closedBall _ _
  have hρ (z : ι → ℝ) (hz : z ∈ S) : |b z| ≤ ρ := by
    have hcoord (j : ι) : |z j| ≤ 2 := by
      have hz' : ‖z‖ ≤ 2 := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hz
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm z j).trans hz'
    obtain ⟨h₁,h₂,_⟩ := geometric_base_bounds V hcoord (hV z)
    exact ((abs_of_nonneg h₁).le.trans h₂).trans (le_max_right _ _)
  obtain ⟨K,hK,hbound⟩ := compact_geometric_remainder hS hf hb hρp.le hρl.le hρ
  have hr : Tendsto (fun m : ℕ =>
      K*((m:ℝ)^p*((m.sqrt:ℝ)+1)^2*ρ^(m.sqrt+1-2))) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_geometric hρp hρl p).const_mul K
  filter_upwards [tendsto_nat_sqrt_atTop.eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp hr ε hε] with m hm hsmall z hz k hk
  have hz' : z ∈ S := by
    change z ∈ Metric.closedBall (0 : ι → ℝ) 2
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    simpa only [Real.norm_eq_abs] using hz
  have heq : (fun y => eval y U/eval y V-eval y (chartTrunc U V m)) =
      fun y => f y * (b y)^(m.sqrt+1) :=
    funext fun y => chartTrunc_error U V m y (hden y)
  rw [heq]
  calc
    _ ≤ (m:ℝ)^p * (K*((m.sqrt+1:ℕ):ℝ)^2*ρ^(m.sqrt+1-2)) :=
      mul_le_mul_of_nonneg_left (hbound _ (by omega) _ hz' k hk) (by positivity)
    _ = K*((m:ℝ)^p*((m.sqrt:ℝ)+1)^2*ρ^(m.sqrt+1-2)) := by push_cast; ring
    _ < ε := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hsmall)

noncomputable def referenceApproximation (m : ℕ) (x : R3) : ℝ :=
  approximation (fun i => restrictChart i referenceNumeratorPoly)
    (fun i => restrictChart i referenceDenominatorPoly) m x

noncomputable def interpolationApproximation (i : Fin 3) (j : Fin 2) (m : ℕ) (x : R3) : ℝ :=
  approximation (fun c => restrictChart c (interpolationNumeratorPoly i (tangent i j)))
    (fun c => restrictChart c interpolationDenominatorPoly) m x

theorem referenceChart_uniform_c2 (i : Fin 3) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ChartVec i, (∀ j, |z j| ≤ 2) → ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k
        (fun y => transportedScore (chartIn i y) -
          eval y (chartTrunc (restrictChart i referenceNumeratorPoly)
            (restrictChart i referenceDenominatorPoly) m)) z‖ < ε := by
  have h (z : ChartVec i) : transportedScore (chartIn i z) =
      eval z (restrictChart i referenceNumeratorPoly) /
        eval z (restrictChart i referenceDenominatorPoly) := by
    rw [eval_restrictChart,eval_restrictChart,eval_reference_poly (chartIn_ne_zero i z)]
  simp_rw [h]
  exact chartTrunc_uniform_c2 _ _ (reference_chart_denominator i) p hε

theorem interpolationChart_uniform_c2 (c i : Fin 3) (j : Fin 2) (p : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ChartVec c, (∀ k, |z k| ≤ 2) → ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k
        (fun y => interpolation i (tangent i j) (chartIn c y) -
          eval y (chartTrunc (restrictChart c (interpolationNumeratorPoly i (tangent i j)))
            (restrictChart c interpolationDenominatorPoly) m)) z‖ < ε := by
  have h (z : ChartVec c) : interpolation i (tangent i j) (chartIn c z) =
      eval z (restrictChart c (interpolationNumeratorPoly i (tangent i j))) /
        eval z (restrictChart c interpolationDenominatorPoly) := by
    rw [eval_restrictChart,eval_restrictChart,eval_interpolation_poly i _ (chartIn_ne_zero c z)]
  simp_rw [h]
  exact chartTrunc_uniform_c2 _ _ (interpolation_chart_denominator c) p hε

#print axioms chartTrunc_uniform_c2
#print axioms referenceChart_uniform_c2
#print axioms interpolationChart_uniform_c2

end Qi.RealConstruction
