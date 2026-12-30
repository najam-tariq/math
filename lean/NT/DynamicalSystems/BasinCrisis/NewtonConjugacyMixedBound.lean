import NT.DynamicalSystems.BasinCrisis.NewtonConjugacyRemainderSplit

namespace BasinCrisis
namespace CoupledNewtonData

open Set

noncomputable section

private theorem norm_scalar_vector_difference {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (a b : ℂ) (x y : V) :
    ‖a • x-b • y‖ ≤ ‖a‖*‖x-y‖+‖a-b‖*‖y‖ := by
  rw [show a • x-b • y = a • (x-y)+(a-b) • y by module]
  exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))

private theorem exp_diff_on_small_ball {x y : ℂ} (hx : ‖x‖ ≤ 1/4) (hy : ‖y‖ ≤ 1/4) :
    ‖Complex.exp x-Complex.exp y‖ ≤ 4*‖x-y‖ := by
  have hs := (norm_sub_le x y).trans (add_le_add hx hy)
  have ht : ‖x-y‖ < 1 := by linarith
  have he := Complex.locally_lipschitz_exp (r:=1) (by norm_num) le_rfl y x ht
  have hm := Complex.norm_exp_sub_one_le (hy.trans (by norm_num))
  have hy' : ‖Complex.exp y‖ ≤ 2 := by
    have h := norm_sub_norm_le (Complex.exp y) (1:ℂ)
    rw [norm_one] at h
    linarith
  exact he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy' (by norm_num : (0:ℝ) ≤ 1+1))
    (norm_nonneg _)).trans_eq (by ring))

/-- Both tangent columns are derivatives of the actual old ambient
conjugacy defects. Their difference costs one Cauchy gap on the
difference of those defects. -/
theorem omitted_tangent_column_difference
    {s R α β μ ν μ' ν' A : ℝ}
    {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
    (IRead : NewtonConjugacyReads I) (JRead : NewtonConjugacyReads J) (h : s < R)
    (z : fourierStrip s)
    (hI : HasFDerivAt I.G (I.D (I.bareOld z)) (I.bareOld z))
    (hJ : HasFDerivAt J.G (J.D (J.bareOld z)) (J.bareOld z))
    (hIA : DifferentiableOn ℂ I.oldDefect (fourierStrip R))
    (hJA : DifferentiableOn ℂ J.oldDefect (fourierStrip R))
    (hA : ∀ w ∈ fourierStrip R, ‖I.oldDefect w-J.oldDefect w‖ ≤ A) :
    ‖I.omittedTangentColumn z-J.omittedTangentColumn z‖ ≤ A/((R-s)/2) := by
  have hh := ((IRead.old_defect_hasDeriv z hI).sub (JRead.old_defect_hasDeriv z hJ)).deriv
  have hm := newton_strip_derivative_bound h (hIA.sub hJA) hA z.property.le
  rw [hh] at hm
  exact hm

private theorem norm_frame_phase_le (x : NewtonFrameVec) : ‖x.1‖ ≤ ‖x‖ :=
  le_max_left _ _

private theorem norm_frame_slow_le (x : NewtonFrameVec) : ‖x.2.2‖ ≤ ‖x‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Compare the actual conjugacy residuals of two solved top steps.
Each contribution from moving an old frame or changing an old
defect is multiplied by a correction or another defect. -/
theorem newton_actual_conjugacy_mixed_bound
    {s α β μ ν μ' ν' : ℝ}
    {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
    (IRead : NewtonConjugacyReads I) (JRead : NewtonConjugacyReads J)
    (hI : I.coeff.NewtonTopRows (newtonFast α I.fast) (newtonCohomology s α) I.p)
    (hJ : J.coeff.NewtonTopRows (newtonFast β J.fast) (newtonCohomology s β) J.p)
    (z : fourierStrip s) (hD : ‖I.oldScaleDefect z‖ ≤ 1/4) (hE : ‖J.oldScaleDefect z‖ ≤ 1/4) :
    let u := newtonDirectionAt I.p z
    let v := newtonDirectionAt J.p z
    let d := I.oldScaleDefect z
    let e := J.oldScaleDefect z
    let F := I.shiftedSlowVector z
    let G := J.shiftedSlowVector z
    let R := newtonTaylorRemainder I.G I.D (I.bareOld z) (I.stepIncrement z)
    let S := newtonTaylorRemainder J.G J.D (J.bareOld z) (J.stepIncrement z)
    ‖I.newDefect z-J.newDefect z‖ ≤
      (‖u‖*‖I.omittedTangentColumn z-J.omittedTangentColumn z‖+
        ‖u-v‖*‖J.omittedTangentColumn z‖)+
      (‖F‖*(4*‖d-e‖*‖u‖+2*‖e‖*‖u-v‖)+‖F-G‖*(2*‖e‖*‖v‖))+
      ‖R-S‖ := by
  let u := newtonDirectionAt I.p z
  let v := newtonDirectionAt J.p z
  let d := I.oldScaleDefect z
  let e := J.oldScaleDefect z
  let F := I.shiftedSlowVector z
  let G := J.shiftedSlowVector z
  let R := newtonTaylorRemainder I.G I.D (I.bareOld z) (I.stepIncrement z)
  let S := newtonTaylorRemainder J.G J.D (J.bareOld z) (J.stepIncrement z)
  let a := (Complex.exp d-1)*u.2.2
  let b := (Complex.exp e-1)*v.2.2
  have hPhase := norm_scalar_vector_difference u.1 v.1 (I.omittedTangentColumn z) (J.omittedTangentColumn z)
  have hp : ‖u.1 • I.omittedTangentColumn z-v.1 • J.omittedTangentColumn z‖ ≤
      ‖u‖*‖I.omittedTangentColumn z-J.omittedTangentColumn z‖+
        ‖u-v‖*‖J.omittedTangentColumn z‖ :=
    hPhase.trans (add_le_add
      (mul_le_mul_of_nonneg_right (norm_frame_phase_le u) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_frame_phase_le (u-v)) (norm_nonneg _)))
  have he : ‖Complex.exp e-1‖ ≤ 2*‖e‖ := Complex.norm_exp_sub_one_le (hE.trans (by norm_num))
  have hdt : ‖(Complex.exp d-1)-(Complex.exp e-1)‖ ≤ 4*‖d-e‖ := by
    rw [show (Complex.exp d-1)-(Complex.exp e-1)=Complex.exp d-Complex.exp e by ring]
    exact exp_diff_on_small_ball hD hE
  have hq : ‖a-b‖ ≤ 4*‖d-e‖*‖u‖+2*‖e‖*‖u-v‖ := by
    unfold a b
    rw [show (Complex.exp d-1)*u.2.2-(Complex.exp e-1)*v.2.2 =
      ((Complex.exp d-1)-(Complex.exp e-1))*u.2.2+(Complex.exp e-1)*(u.2.2-v.2.2) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hdt (norm_frame_slow_le u) (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul he (norm_frame_slow_le (u-v)) (norm_nonneg _) (by positivity))))
  have hb : ‖b‖ ≤ 2*‖e‖*‖v‖ :=
    (norm_mul_le _ _).trans (mul_le_mul he (norm_frame_slow_le v) (norm_nonneg _) (by positivity))
  have hSlow : ‖a • F-b • G‖ ≤
      ‖F‖*(4*‖d-e‖*‖u‖+2*‖e‖*‖u-v‖)+‖F-G‖*(2*‖e‖*‖v‖) := by
    rw [show a • F-b • G = (a-b) • F+b • (F-G) by module]
    have h₁ : ‖(a-b) • F‖ ≤ (4*‖d-e‖*‖u‖+2*‖e‖*‖u-v‖)*‖F‖ :=
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    have h₂ : ‖b • (F-G)‖ ≤ (2*‖e‖*‖v‖)*‖F-G‖ :=
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  rw [IRead.new_defect_split hI z,JRead.new_defect_split hJ z]
  change ‖u.1 • I.omittedTangentColumn z+a • F+R-(v.1 • J.omittedTangentColumn z+b • G+S)‖ ≤ _
  rw [show u.1 • I.omittedTangentColumn z+a • F+R-(v.1 • J.omittedTangentColumn z+b • G+S) =
    (u.1 • I.omittedTangentColumn z-v.1 • J.omittedTangentColumn z)+(a • F-b • G)+(R-S) by abel]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hSlow)) le_rfl)

set_option maxHeartbeats 750000 in
/-- The actual next conjugacy defect comparison on a common ambient
ball. In the last two terms the physical base and correction are
the actual ones used in the solved Newton steps. -/
theorem newton_actual_conjugacy_mixed_on_ball
    {s α β μ ν μ' ν' r M B N : ℝ}
    {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
    (IRead : NewtonConjugacyReads I) (JRead : NewtonConjugacyReads J)
    (hI : I.coeff.NewtonTopRows (newtonFast α I.fast) (newtonCohomology s α) I.p)
    (hJ : J.coeff.NewtonTopRows (newtonFast β J.fast) (newtonCohomology s β) J.p)
    (z : fourierStrip s) (hD : ‖I.oldScaleDefect z‖ ≤ 1/4) (hE : ‖J.oldScaleDefect z‖ ≤ 1/4)
    (A : NewtonDeckAmbient) (c : NewtonParameterizedState)
    (hIG : I.G = A.G) (hJG : J.G = A.G) (hID : I.D = A.first) (hJD : J.D = A.first)
    (hBall : Metric.closedBall c r ⊆ A.tube) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hx : I.bareOld z ∈ Metric.closedBall c (r-M)) (hy : J.bareOld z ∈ Metric.closedBall c (r-M))
    (hw : ‖I.stepIncrement z‖ ≤ M) (hv : ‖J.stepIncrement z‖ ≤ M)
    (hHB : ∀ z ∈ Metric.closedBall c r, ‖A.second z‖ ≤ B)
    (hEntries : ∀ z ∈ Metric.closedBall c r, ∀ i j,
      ‖fderiv ℂ (A.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) z‖ ≤ N) :
    let u := newtonDirectionAt I.p z
    let v := newtonDirectionAt J.p z
    let d := I.oldScaleDefect z
    let e := J.oldScaleDefect z
    let F := I.shiftedSlowVector z
    let G := J.shiftedSlowVector z
    ‖I.newDefect z-J.newDefect z‖ ≤
      (‖u‖*‖I.omittedTangentColumn z-J.omittedTangentColumn z‖+
        ‖u-v‖*‖J.omittedTangentColumn z‖)+
      (‖F‖*(4*‖d-e‖*‖u‖+2*‖e‖*‖u-v‖)+‖F-G‖*(2*‖e‖*‖v‖))+
      (B*M*‖I.stepIncrement z-J.stepIncrement z‖+
        25*N*‖J.stepIncrement z‖^2*‖I.bareOld z-J.bareOld z‖) := by
  refine (newton_actual_conjugacy_mixed_bound IRead JRead hI hJ z hD hE).trans (add_le_add le_rfl ?_)
  rw [hIG,hJG,hID,hJD]
  exact A.mixed_taylor_on_ball hBall hB hN hx hy hw hv hHB hEntries

#print axioms omitted_tangent_column_difference
#print axioms newton_actual_conjugacy_mixed_bound
#print axioms newton_actual_conjugacy_mixed_on_ball

end
end CoupledNewtonData
end BasinCrisis
