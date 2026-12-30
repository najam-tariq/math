import NT.DynamicalSystems.AutonomousAttractor.RoofQuotientTopology
import Mathlib.Geometry.Manifold.ChartedSpace

namespace AutonomousStrange.BaseProjective

open Filter Function Set Topology
open scoped Topology
noncomputable section

open ResponseTriangular

theorem reduceClock_openQuotient : IsOpenQuotientMap reduceClock := by
  have hC : IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hI : IsOpenQuotientMap (id : ℝ→ℝ) := IsOpenQuotientMap.id
  exact ((hC.prodMap hC).prodMap (hC.prodMap hI)).prodMap hI

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof
local notation "M" => RoofClock.RoofSpace (C)

theorem responseRoof_topologicalData : RoofClock.TopologicalData (C) where
  base := continuous_sectionReturn p β i
  inv := continuous_sectionBackward p β i
  roof := (continuous_circleRoof hQ c).comp continuous_fst.snd

/-- The Euclidean signed coordinates followed by the open quotient map. -/
def signedProjection (v : VT) : M := (C).normalize (reduceClock v)

theorem signedProjection_openQuotient :
    IsOpenQuotientMap (signedProjection p β i hQ c hRoof) :=
  ((C).normalize_openQuotient (responseRoof_topologicalData p β i hQ c hRoof)).comp
    reduceClock_openQuotient

theorem signedProjection_injOn_ball (z : VT) :
    InjOn (signedProjection p β i hQ c hRoof) (Metric.ball z (1/4)) := by
  intro x hx y hy he
  exact readSignedClock_injOn_ball p β i hQ c hRoof z hx hy
    (congrArg RoofClock.RoofSpace.val he)

theorem roofSpace_t2 : T2Space M :=
  (C).t2_roofSpace (responseRoof_topologicalData p β i hQ c hRoof)

theorem roofSpace_secondCountable : SecondCountableTopology M :=
  (C).secondCountable_roofSpace (responseRoof_topologicalData p β i hQ c hRoof)

theorem roofSpace_time_continuous :
    Continuous (uncurry (C).topologicalTime) :=
  (C).continuous_topologicalTime (responseRoof_topologicalData p β i hQ c hRoof)

/-- A Euclidean signed ball is homeomorphic to its open image even
when its center is a point of the seam. -/
def signedChartInv (z : VT) : OpenPartialHomeomorph VT M := by
  let h := signedProjection_openQuotient p β i hQ c hRoof
  exact OpenPartialHomeomorph.ofContinuousOpen
    ((signedProjection_injOn_ball p β i hQ c hRoof z).toPartialEquiv
      (signedProjection p β i hQ c hRoof) (Metric.ball z (1/4)))
    h.continuous.continuousOn h.isOpenMap Metric.isOpen_ball

@[simp] theorem signedChartInv_apply (z v : VT) :
    signedChartInv p β i hQ c hRoof z v = signedProjection p β i hQ c hRoof v := rfl

@[simp] theorem signedChartInv_source (z : VT) :
    (signedChartInv p β i hQ c hRoof z).source = Metric.ball z (1/4) := rfl

@[simp] theorem signedChartInv_target (z : VT) :
    (signedChartInv p β i hQ c hRoof z).target =
      signedProjection p β i hQ c hRoof '' Metric.ball z (1/4) := rfl

/-- The full response suspension is charted over the actual five real
coordinates. This is a topological atlas, not a smooth atlas assertion. -/
@[implicit_reducible] def responseRoofChartedSpace : ChartedSpace VT M := by
  let h := (signedProjection_openQuotient p β i hQ c hRoof).surjective
  let E := signedChartInv p β i hQ c hRoof
  let pre (x : M) := (h x).choose
  refine ⟨range (fun v => (E v).symm),fun x => (E (pre x)).symm,?_,?_⟩
  · intro x
    change x∈(E (pre x)).target
    rw [signedChartInv_target]
    exact ⟨pre x,Metric.mem_ball_self (by norm_num),(h x).choose_spec⟩
  · intro x
    exact ⟨pre x,rfl⟩

/-- The quotient time action is the same signed lift checked before the
topology was installed. -/
theorem topologicalTime_signed_lift (q : V) (s t : ℝ) (n : ℕ) :
    ∃ L : VT→VT, HasFDerivAt L (returnClockDeriv p β i Q c q n) (q,s) ∧
      ∀ᶠ v : VT in 𝓝 (q,s), (C).topologicalTime t (signedProjection p β i hQ c hRoof v) =
        signedProjection p β i hQ c hRoof (L v) := by
  obtain ⟨L,hL,hE⟩ := responseClock_signed_time_deriv p β i hQ c hRoof q s t n
  exact ⟨L,hL,hE.mono (fun v hv => RoofClock.RoofSpace.ext hv)⟩

/-- Translation in signed height is an isometry of the model space. -/
def signedTranslate (t : ℝ) (v : VT) : VT := (v.1,v.2+t)

theorem signedTranslate_isometry (t : ℝ) : Isometry (signedTranslate t) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [signedTranslate,Prod.dist_eq,dist_add_right]

theorem signedProjection_time (t : ℝ) (v : VT) :
    (C).topologicalTime t (signedProjection p β i hQ c hRoof v) =
      signedProjection p β i hQ c hRoof (signedTranslate t v) := by
  exact (C).time_normalize t (reduceClock v)

/-- In the signed chart centered at the translated point, the time action
is literally height translation. The formula applies even when the
fundamental-strip representative of the image is on a return seam. -/
theorem signedChart_time_translation (t : ℝ) (z v : VT) (hv : v∈Metric.ball z (1/4)) :
    (signedChartInv p β i hQ c hRoof (signedTranslate t z)).symm
      ((C).topologicalTime t (signedProjection p β i hQ c hRoof v)) = signedTranslate t v := by
  rw [signedProjection_time]
  let E := signedChartInv p β i hQ c hRoof (signedTranslate t z)
  change E.symm (E (signedTranslate t v)) = signedTranslate t v
  apply E.left_inv
  change signedTranslate t v ∈ Metric.ball (signedTranslate t z) (1/4)
  rwa [Metric.mem_ball,(signedTranslate_isometry t).dist_eq]

theorem signedModel_finrank : Module.finrank ℝ VT = 5 := by
  simp [VT,V,Module.finrank_prod]

def signedChartTimeMap (out : VT) (t : ℝ) (v : VT) : VT :=
  (signedChartInv p β i hQ c hRoof out).symm
    ((C).topologicalTime t (signedProjection p β i hQ c hRoof v))

/-- The checked fixed-time derivative is now the derivative of a map between
actual open charts of the quotient, not just of an abstract lift. -/
theorem roofTime_deriv_in_open_charts (q : V) (s t : ℝ) (n : ℕ) :
    ∃ out : VT, (C).topologicalTime t (signedProjection p β i hQ c hRoof (q,s)) =
        signedProjection p β i hQ c hRoof out ∧
      HasFDerivAt (signedChartTimeMap p β i hQ c hRoof out t)
        (returnClockDeriv p β i Q c q n) (q,s) := by
  obtain ⟨L,hL,hRep⟩ := topologicalTime_signed_lift p β i hQ c hRoof q s t n
  let out := L (q,s)
  refine ⟨out,hRep.self_of_nhds,hL.congr_of_eventuallyEq ?_⟩
  have hNear : ∀ᶠ v : VT in 𝓝 (q,s), L v∈Metric.ball out (1/4) :=
    hL.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  filter_upwards [hNear,hRep] with v hv he
  unfold signedChartTimeMap
  rw [he]
  let E := signedChartInv p β i hQ c hRoof out
  change E.symm (E (L v)) = L v
  exact E.left_inv hv

/-- The elapsed-time logarithmic rate is zero in the indicated open
source and target charts, with no exceptional crossing times. -/
theorem roofTime_rate_in_open_charts (q : V) (s : ℝ) {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ =>
      Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ)) atTop (𝓝 rate)) :
    ∃ out : ℝ→VT,
      (∀ t, (C).topologicalTime t (signedProjection p β i hQ c hRoof (q,s)) =
        signedProjection p β i hQ c hRoof (out t)) ∧
      Tendsto (fun t : ℝ =>
        Real.log ‖fderiv ℝ (signedChartTimeMap p β i hQ c hRoof (out t) t) (q,s)‖/t)
        atTop (𝓝 0) := by
  choose out hOut hD using (fun t =>
    roofTime_deriv_in_open_charts p β i hQ c hRoof q s t (timeReturnCount p β i hQ c hRoof q s t))
  refine ⟨out,hOut,?_⟩
  exact (responseClock_branch_physical_rate_zero p β i hQ c hRoof q s hRate hFiber).congr
    (fun t => by rw [(hD t).fderiv])

#print axioms signedProjection_openQuotient
#print axioms roofSpace_t2
#print axioms responseRoofChartedSpace
#print axioms roofSpace_time_continuous
#print axioms topologicalTime_signed_lift
#print axioms signedChart_time_translation
#print axioms signedModel_finrank
#print axioms roofTime_deriv_in_open_charts
#print axioms roofTime_rate_in_open_charts

end
end AutonomousStrange.BaseProjective
