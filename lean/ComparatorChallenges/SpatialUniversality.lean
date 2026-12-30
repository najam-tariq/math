/- Frozen reference for family 052. Keep separate from the candidate import graph. -/
import NT.DynamicalSystems.SpatialUniversality.ModelAttractor
import NT.DynamicalSystems.SpatialUniversality.PhysicalReturns
import NT.DynamicalSystems.SpatialUniversality.AlternatingLimit

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

open Parameter

/-- The inverse-slope property used to retain the critical order under
composition. It is separate from the four Appendix A shape conditions. -/
def RegularInverse (G : ℝ→ℝ) : Prop :=
  ∀ z∈Ioo (0:ℝ) 1, G z=1/2 → deriv G z≠0

def SelectionTest (f : ℝ→ℝ) (b : ℝ) : Prop :=
  let A := firstSequence f (1/2) (1/2)
  (∀ n, leastPeriodAt f (1/2) (A n)=2^n ∧ A n<b) ∧
  (∀ n, IsLeast (after f (1/2) (2^(n+1)) (A n)) (A (n+1))) ∧
  ((Tendsto A atTop (𝓝 b) ∧ RawSelection f (1/2) A) ↔
    (∀ p∈Ioo (1/2:ℝ) b, ¬Parameter.Alternating f (1/2) p) ∧
    (∀ n, 0<signedReturn f (1/2) n (A (n+1))) ∧
    (∀ n, ∀ t∈Ioo (A n) (A (n+1)), signedReturn f (1/2) n t≠0))

theorem hump_selection {f : ℝ→ℝ} {b : ℝ} (h : Hump f) (hb : 1/2<b)
    (halt : Parameter.Alternating f (1/2) b) : SelectionTest f b := by
  have hmax : IsLocalMax f (1/2) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)] with x hx
    rcases eq_or_ne x (1/2) with he|he
    · exact (congrArg f he).le
    · exact (h.unique_peak x hx he).le.trans_eq h.peak.symm
  have hs : leastPeriodAt f (1/2) (1/2)=1 := by
    apply minimalPeriod_eq_one_iff_isFixedPt.mpr
    change 1/2*f (1/2)=(1:ℝ)/2
    rw [h.peak,mul_one]
  obtain ⟨hperiod,hfirst⟩ := first_below_alternating h.smooth hmax.deriv_eq_zero hs hb halt
  exact ⟨hperiod,hfirst,literal_limit_iff h.smooth hmax.deriv_eq_zero hs hb halt⟩

structure FailedCandidate (a : ℝ) (F : ℝ→ℝ) : Prop where
  model : LinearModel a F
  dynamics : TrappingDynamics a F
  normalized : ∀ n : ℕ, ∀ x∈core a, (F^[2^n]) (((-a)^n)*x)/(-a)^n=F x
  obstruction : ∃ q∈Ioo (0:ℝ) 1, transition a q=q ∧ CoreObstruction a q F
  hump : Hump (shape a F)
  parameter : level a∈Ioo (1/2:ℝ) 1
  fixed_points : ∀ p∈Ioo (99/100*level a) 1, TerminalPair (shape a F) p
  concavity : StrictConcaveOn ℝ (peakComponent (shape a F)) (shape a F)
  physical : PhysicalFailure a (mult a F)
  roots : SelectionTest (shape a F) (level a)
  fails : ¬RegularInverse (mult a F)

theorem LinearModel.failure {a : ℝ} {F : ℝ→ℝ} (h : LinearModel a F) :
    FailedCandidate a F := by
  have hp := h.a_pos
  obtain ⟨hl,hu⟩ := level_bounds h.scale
  have hb : (1:ℝ)/2<level a := by linarith only [hl]
  have hf := physical_failure h
  have halt : Parameter.Alternating (shape a F) (1/2) (level a) := by
    intro n
    change 0<(-1:ℝ)^n * (((mult a F)^[2^n]) (1/2) - 1/2)
    rw [(hf.1 n).1,←mul_div_assoc,←mul_pow,neg_mul_neg,one_mul]
    positivity
  refine ⟨h,h.trapping,fun n => (h.identities.2.2 n).2.2,
    archived_quadratic_core_obstruction h.toArchivedCore,shape_hump h,⟨hb,hu⟩,
    fun _ hp => shape_terminal h hp,physical_fences h,hf,hump_selection (shape_hump h) hb halt,?_⟩
  intro hreg
  obtain ⟨z,hz,hc,hd,_⟩ := hf.2
  exact hreg z ⟨(by norm_num : (0:ℝ)<1/2).trans hz.1,hz.2⟩ hc hd.deriv

/-- A verified failure for the entire scale-changing route. This is not
a statement that spatial universality is false. -/
theorem spatial_obstruction (a : ℝ) (ha : ScaleRange a) :
    (∃! F : ℝ→ℝ, FailedCandidate a F) ∧
    ¬∃ G : ℝ→ℝ, LinearModel a G ∧ RegularInverse (mult a G) := by
  obtain ⟨F,hF⟩ := linear_model_exists ha
  refine ⟨⟨F,hF.failure,?_⟩,?_⟩
  · intro G hG
    have hg := hG.model
    funext x
    rcases le_total x (-a) with h|h
    · rw [hg.left x h,hF.left x h]
    rcases le_total x 1 with h'|h'
    · exact hg.toExactModel.unique hF.toExactModel ⟨h,h'⟩
    · rw [hg.right x h',hF.right x h']
  · rintro ⟨G,hG,hr⟩
    exact hG.failure.fails hr

theorem archived_scales :
    (∃! F : ℝ→ℝ, FailedCandidate (249/1000) F) ∧
    (∃! F : ℝ→ℝ, FailedCandidate (1/4) F) :=
  ⟨(spatial_obstruction _ (by norm_num [ScaleRange])).1,
    (spatial_obstruction _ (by norm_num [ScaleRange])).1⟩

#print axioms hump_selection
#print axioms LinearModel.failure
#print axioms spatial_obstruction
#print axioms archived_scales

end
end FeigenbaumSpatial
