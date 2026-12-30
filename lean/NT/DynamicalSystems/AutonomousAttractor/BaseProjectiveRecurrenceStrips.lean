import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalWidths
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
open scoped ENNReal
noncomputable section

def realRecurrenceStrip (K : Set ℝ) (f : ℝ → ℝ) (c R : ℝ) : Set ℝ :=
  K ∩ {t | |f t-c| ≤ R}

/-- An increasing real branch with slope at least `s` can spend at
most `2R/s` of twist measure in a strip of radius `R`. This works for
any allowed subset of the branch domain. -/
theorem realRecurrenceStrip_volume_le {K : Set ℝ} {f : ℝ → ℝ} {s R : ℝ}
    (hs : 0 < s) (c : ℝ)
    (h : ∀ x∈K, ∀ y∈K, x ≤ y → s*(y-x) ≤ f y-f x) :
    volume (realRecurrenceStrip K f c R) ≤ ENNReal.ofReal (2*R/s) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le_iff.mpr ?_)
  intro x hx y hy
  have hxb : |f x-c| ≤ R := hx.2
  have hyb : |f y-c| ≤ R := hy.2
  have hx' := abs_le.mp hxb
  have hy' := abs_le.mp hyb
  have hsub : |x-y| ≤ 2*R/s := by
    apply abs_le.mpr
    constructor
    · by_cases hxy : x ≤ y
      · have he := h x hx.1 y hy.1 hxy
        have hh : y-x ≤ 2*R/s := (le_div_iff₀ hs).mpr (by
          rw [mul_comm]
          linarith [hx'.1,hy'.2])
        linarith
      · have hR : 0 ≤ R := (abs_nonneg _).trans hxb
        have hB : 0 ≤ 2*R/s := by positivity
        linarith
    · by_cases hyx : y ≤ x
      · have he := h y hy.1 x hx.1 hyx
        exact (le_div_iff₀ hs).mpr (by rw [mul_comm]; linarith [hy'.1,hx'.2])
      · have hR : 0 ≤ R := (abs_nonneg _).trans hxb
        have hB : 0 ≤ 2*R/s := by positivity
        linarith
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal hsub

def initialRealAnchor (b τ : ℝ) (i : InitialArcLabel) : ℝ :=
  initialEndpoint (initialBandRadius b) τ i false

def initialAnchor (b τ : ℝ) (i : InitialArcLabel) : UnitAddCircle :=
  (initialRealAnchor b τ i:UnitAddCircle)

theorem initialRealAnchor_continuous (b : ℝ) (i : InitialArcLabel) :
    Continuous (fun τ => initialRealAnchor b τ i) := by
  unfold initialRealAnchor initialEndpoint
  dsimp only
  have h : Continuous (fun τ => sineInverse (initialEndpointLevel (initialBandRadius b) τ i false)) := by
    have hl : Continuous (fun τ => initialEndpointLevel (initialBandRadius b) τ i false) := by
      unfold initialEndpointLevel initialLevel
      split
      · exact (continuous_const.sub continuous_id).add continuous_const
      · exact (continuous_const.sub continuous_id).sub continuous_const
    exact (Real.continuous_arcsin.comp hl).div_const _
  split <;> first | exact h | exact continuous_const.sub h

def anchorDifference (b : ℝ) (i j : InitialArcLabel) (τ : ℝ) : ℝ :=
  initialRealAnchor b τ j-initialRealAnchor b τ i

theorem anchorDifference_expands (b : ℝ) (hb : 24 ≤ b)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    {x y : ℝ} (hx : x∈initialTwistWindow) (hy : y∈initialTwistWindow) (hxy : x ≤ y) :
    initialVelocityMargin*(y-x) ≤ anchorDifference b i j y-anchorDifference b i j x := by
  let F (τ : ℝ) := anchorDifference b i j τ-initialVelocityMargin*τ
  let δ := initialBandRadius b
  let d (τ : ℝ) := initialEndpointVelocity δ τ j false -
    initialEndpointVelocity δ τ i false - initialVelocityMargin
  have hδ := initialBandRadius_pos_le hb
  have hC : Continuous F :=
    ((initialRealAnchor_continuous b j).sub (initialRealAnchor_continuous b i)).sub
      (continuous_const.mul continuous_id)
  have hv : ∀ τ∈initialTwistWindow, HasDerivAt F (d τ) τ := by
    intro τ hτ
    have hmul : HasDerivAt (fun u : ℝ => initialVelocityMargin*u) initialVelocityMargin τ := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id τ).const_mul initialVelocityMargin
    exact ((initialEndpoint_hasDerivAt hδ.1.le hδ.2 hτ j false).sub
      (initialEndpoint_hasDerivAt hδ.1.le hδ.2 hτ i false)).sub hmul
  have hm : MonotoneOn F initialTwistWindow := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hC.continuousOn
    · intro τ hτ
      exact (hv τ (interior_subset hτ)).hasDerivWithinAt
    · intro τ hτ
      have hp := initialEndpointVelocity_ordered hδ.1.le hδ.2 (interior_subset hτ) hij false false
      change 0 ≤ initialEndpointVelocity δ τ j false-initialEndpointVelocity δ τ i false-initialVelocityMargin
      linarith
  have h := hm hx hy hxy
  change anchorDifference b i j x-initialVelocityMargin*x ≤
    anchorDifference b i j y-initialVelocityMargin*y at h
  linarith only [h]

#print axioms realRecurrenceStrip_volume_le
#print axioms anchorDifference_expands

end
end AutonomousStrange.BaseProjective
