import NT.DynamicalSystems.BasinCrisis.PhysicalNewtonNeutral
import NT.DynamicalSystems.BasinCrisis.SheetChartJetBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

namespace BasinCrisis

noncomputable section

/-- Read the real part of a bounded strip function along the real
axis. This is the lift used for the phase and height displacements. -/
def newtonRealAxis {s : ℝ} (f : NewtonAnalytic s) (x : ℝ) : ℝ :=
  (stripExtend f.val (x:ℂ)).re

theorem newtonRealAxis_apply {s : ℝ} (hs : 0 < s) (f : NewtonAnalytic s) (x : ℝ) :
    newtonRealAxis f x = (f.val (stripRealPoint hs x)).re := by
  have hx : (x:ℂ) ∈ fourierStrip s := (stripRealPoint hs x).property
  rw [newtonRealAxis,stripExtend_apply _ hx]
  rfl

theorem newtonRealAxis_restrict {s t : ℝ} (ht : 0 < t) (h : t ≤ s) (f : NewtonAnalytic s) :
    newtonRealAxis (newtonRestrict h f) = newtonRealAxis f := by
  funext x
  rw [newtonRealAxis_apply ht,newtonRealAxis_apply (ht.trans_le h)]
  rfl

theorem newtonRealAxis_hasDerivAt {s t : ℝ} (ht : 0 < t) (h : t < s)
    (f : NewtonAnalytic s) (x : ℝ) :
    HasDerivAt (newtonRealAxis f) (newtonRealAxis (newtonAnalyticDerivative h f) x) x := by
  have hx : (x:ℂ) ∈ fourierStrip s := (stripRealPoint (ht.trans h) x).property
  have hh := (f.property.1.differentiableAt (isOpen_fourierStrip s |>.mem_nhds hx)).hasDerivAt
  rw [newtonRealAxis_apply ht,newtonAnalyticDerivative_apply]
  exact hh.real_of_complex

/-- Each differentiation spends half the remaining width. The bound
depends only on the initial width and the number of derivatives. -/
def newtonAxisJetFactor : ℕ→ℝ→ℝ
  | 0, _ => 1
  | n+1, s => max 1 (newtonAxisJetFactor n (s/2)*(4/s))

theorem newtonAxisJetFactor_one_le (n : ℕ) (s : ℝ) : 1 ≤ newtonAxisJetFactor n s := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem newtonRealAxis_value_bound {s : ℝ} (hs : 0 < s) (f : NewtonAnalytic s) (x : ℝ) :
    |newtonRealAxis f x| ≤ ‖f.val‖ := by
  rw [newtonRealAxis_apply hs]
  exact (Complex.abs_re_le_norm _).trans (f.val.norm_coe_le_norm _)

theorem newtonRealAxis_cauchy_jets (n : ℕ) {s : ℝ} (hs : 0 < s) (f : NewtonAnalytic s) :
    ContDiff ℝ n (newtonRealAxis f) ∧
      UniformChartJets (newtonRealAxis f) n (newtonAxisJetFactor n s*‖f.val‖) := by
  induction n generalizing s with
  | zero =>
    refine ⟨contDiff_zero.mpr ?_,fun x j hj => ?_⟩
    · exact continuous_iff_continuousAt.mpr fun x =>
        (newtonRealAxis_hasDerivAt (half_pos hs) (half_lt_self hs) f x).continuousAt
    · interval_cases j
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,newtonAxisJetFactor,one_mul] using newtonRealAxis_value_bound hs f x
  | succ n ih =>
    let h := half_lt_self hs
    let Df := newtonAnalyticDerivative h f
    let C := newtonAxisJetFactor n (s/2)
    have hC : 0 ≤ C := (zero_le_one : (0:ℝ)≤1).trans (newtonAxisJetFactor_one_le _ _)
    obtain ⟨hc,hB⟩ := ih (half_pos hs) Df
    have hDer (x : ℝ) : HasDerivAt (newtonRealAxis f) (newtonRealAxis Df x) x :=
      newtonRealAxis_hasDerivAt (half_pos hs) h f x
    have he : deriv (newtonRealAxis f)=newtonRealAxis Df := funext fun x => (hDer x).deriv
    have hcd : ContDiff ℝ (n+1:ℕ) (newtonRealAxis f) := by
      push_cast
      rw [contDiff_succ_iff_deriv,he]
      exact ⟨fun x => (hDer x).differentiableAt,by simp,hc⟩
    refine ⟨hcd,fun x j hj => ?_⟩
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (newtonRealAxis_value_bound hs f x).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (newtonAxisJetFactor_one_le (n+1) s) (norm_nonneg f.val))
    | succ j =>
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',he,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hDb : ‖Df.val‖ ≤ (4/s)*‖f.val‖ := by
        have hh := newtonAnalyticDerivative_bound h f
        exact hh.trans_eq (by field_simp [hs.ne']; ring)
      calc
        _ ≤ C*‖Df.val‖ := hB x j (by omega)
        _ ≤ C*((4/s)*‖f.val‖) := mul_le_mul_of_nonneg_left hDb hC
        _ = (C*(4/s))*‖f.val‖ := by ring
        _ ≤ newtonAxisJetFactor (n+1) s*‖f.val‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

namespace CoupledNewtonData

theorem NewtonLimitState.AnalyticRead.real_axis_displacement_bounds
    {s α D : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead) (hs : 0 < s)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (n : ℕ) :
    let a := Y.realPhase-(id:ℝ→ℝ)
    let H := fun θ => (Y.physicalCircle θ).2.2
    let u := newtonRealAxis Y.logScale
    let C := newtonAxisJetFactor n s*D
    (ContDiff ℝ n a ∧ UniformChartJets a n C) ∧
      (ContDiff ℝ n H ∧ UniformChartJets H n C) ∧
      (ContDiff ℝ n u ∧ UniformChartJets u n C) := by
  have hDisp := (newtonActive_dist_components hRoom).1
  have hU := (newtonActive_dist_components hRoom).2.2.1
  change ‖x.1-0‖ ≤ D at hDisp
  change ‖x.2.2.1-0‖ ≤ D at hU
  rw [sub_zero,← Y.displacement] at hDisp
  rw [sub_zero,← Y.scale] at hU
  have hD : 0 ≤ D := (norm_nonneg _).trans hDisp
  have h1 : ‖Y.k.1.val‖ ≤ D := (BoundedContinuousFunction.norm_le hD).2 fun z =>
    (le_max_left _ _).trans (((newtonVectorBounded Y.k).norm_coe_le_norm z).trans hDisp)
  have h2 : ‖Y.k.2.2.val‖ ≤ D := (BoundedContinuousFunction.norm_le hD).2 fun z =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (((newtonVectorBounded Y.k).norm_coe_le_norm z).trans hDisp)
  have haxis (f : NewtonAnalytic s) (hf : ‖f.val‖ ≤ D) :
      ContDiff ℝ n (newtonRealAxis f) ∧
      UniformChartJets (newtonRealAxis f) n (newtonAxisJetFactor n s*D) := by
    have ⟨hc,hj⟩ := newtonRealAxis_cauchy_jets n hs f
    refine ⟨hc,fun x j hj' => (hj x j hj').trans (mul_le_mul_of_nonneg_left hf ?_)⟩
    exact (zero_le_one : (0:ℝ)≤1).trans (newtonAxisJetFactor_one_le _ _)
  have ha : Y.realPhase-(id:ℝ→ℝ)=newtonRealAxis Y.k.1 := by
    funext x
    simp only [Pi.sub_apply,id_eq,NewtonLimitState.AnalyticRead.realPhase,newtonLiftEmbedding,
      Complex.add_re,Complex.ofReal_re,newtonRealAxis,add_sub_cancel_left]
  rw [ha]
  exact ⟨haxis _ h1,haxis _ h2,haxis _ hU⟩

#print axioms newtonRealAxis_cauchy_jets
#print axioms NewtonLimitState.AnalyticRead.real_axis_displacement_bounds

end CoupledNewtonData

end
end BasinCrisis
