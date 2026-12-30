import NT.Analysis.CrackSupport.BaseDatumRefit
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory
open scoped Topology Interval

namespace MumfordShah
noncomputable section

def testLeft (j : ℕ) : ℝ := center j-8*radius j
def testRight (j : ℕ) : ℝ := center j+8*radius j
def testPeriod (j : ℕ) : ℝ := testRight j-testLeft j
def testTwist (j : ℕ) : ℝ := baseDatum (testRight j)-baseDatum (testLeft j)

theorem test_left_lt_right (j : ℕ) : testLeft j < testRight j := by
  dsimp [testLeft,testRight]
  linarith only [radius_pos j]

theorem testPeriod_eq (j : ℕ) : testPeriod j = 16*radius j := by
  unfold testPeriod testLeft testRight
  ring

private theorem base_edge_slope (j : ℕ) {x : ℝ} (hx : |x-center j| = 8*radius j) :
    slope x = 1-siteEta j^3 := by
  have hI : InHalo j x := by unfold InHalo; linarith only [hx,radius_pos j]
  have hρ : |(x-center j)/radius j| = 8 := by
    rw [abs_div,abs_of_pos (radius_pos j),hx,mul_div_cancel_right₀ _ (radius_pos j).ne']
  rw [local_slope hI,slopeTerm,bump.zero _ (by rw [hρ]; norm_num),halo.one _ (by rw [hρ]; norm_num)]
  ring

/-- The genuine datum derivative agrees at the two strip seams. -/
theorem test_slope_matches (j : ℕ) : slope (testRight j) = slope (testLeft j) := by
  have hn : 0 ≤ 8*radius j := mul_nonneg (by norm_num) (radius_pos j).le
  rw [base_edge_slope j (x := testRight j),base_edge_slope j (x := testLeft j)]
  · rw [show testLeft j-center j = -(8*radius j) by unfold testLeft; ring,abs_neg,abs_of_nonneg hn]
  · rw [show testRight j-center j = 8*radius j by unfold testRight; ring,abs_of_nonneg hn]

/-- A single forward lift of the actual datum, enough to represent a cut
interval that wraps once across the matched test-strip seam. -/
def liftedBaseDatum (j : ℕ) (t : ℝ) : ℝ :=
  if t≤testRight j then baseDatum t else baseDatum (t-testPeriod j)+testTwist j

def liftedSlope (j : ℕ) (t : ℝ) : ℝ :=
  if t≤testRight j then slope t else slope (t-testPeriod j)

theorem seam_hasDerivAt {f g : ℝ → ℝ} {b d : ℝ}
    (hf : HasDerivAt f d b) (hg : HasDerivAt g d b) (he : f b=g b) :
    HasDerivAt (fun x => if x≤b then f x else g x) d b := by
  let u (x : ℝ) := if x≤b then f x else g x
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Iio b)] with x hx
    change x < b at hx
    have hu : u x = f x := if_pos hx.le
    have hb : u b = f b := if_pos le_rfl
    change _root_.slope f b x = _root_.slope u b x
    simp only [slope_def_module,hu,hb]
  · have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi b)] with x hx
    change b < x at hx
    have hu : u x = g x := if_neg (not_le_of_gt hx)
    have hb : u b = g b := (if_pos le_rfl).trans he
    change _root_.slope g b x = _root_.slope u b x
    simp only [slope_def_module,hu,hb]

/-- The lifted datum is genuinely differentiable across the seam with the
same explicit slope pieces. -/
theorem liftedBaseDatum_derivative (j : ℕ) (x : ℝ) :
    HasDerivAt (liftedBaseDatum j) (liftedSlope j x) x := by
  let b := testRight j
  let T := testPeriod j
  let Δ := testTwist j
  have hshift (t : ℝ) : HasDerivAt (fun y => baseDatum (y-T)+Δ) (slope (t-T)) t := by
    have hi : HasDerivAt (fun y : ℝ => y-T) 1 t := (hasDerivAt_id t).sub_const T
    simpa only [Function.comp_def,mul_one] using ((baseDatum_derivative (t-T)).comp t hi).add_const Δ
  change HasDerivAt (fun t => if t≤b then baseDatum t else baseDatum (t-T)+Δ)
    (if x≤b then slope x else slope (x-T)) x
  rcases lt_trichotomy x b with hx|hx|hx
  · rw [if_pos hx.le]
    apply (baseDatum_derivative x).congr_of_eventuallyEq
    have hn : ∀ᶠ t in 𝓝 x, t < b := Iio_mem_nhds hx
    exact hn.mono fun t ht => if_pos ht.le
  · subst x
    have ha : b-T = testLeft j := by dsimp only [b,T,testPeriod]; ring
    have hd : slope (b-T) = slope b := by rw [ha]; exact (test_slope_matches j).symm
    rw [if_pos le_rfl]
    apply seam_hasDerivAt (baseDatum_derivative b)
    · exact hd ▸ hshift b
    · rw [ha]
      dsimp only [b,Δ,testTwist]
      ring
  · rw [if_neg (not_le_of_gt hx)]
    apply (hshift x).congr_of_eventuallyEq
    have hn : ∀ᶠ t in 𝓝 x, b < t := Ioi_mem_nhds hx
    exact hn.mono fun t ht => if_neg (not_le_of_gt ht)

theorem liftedBaseDatum_continuous (j : ℕ) : Continuous (liftedBaseDatum j) :=
  continuous_iff_continuousAt.mpr fun t => (liftedBaseDatum_derivative j t).continuousAt

theorem liftedSlope_continuous (j : ℕ) : Continuous (liftedSlope j) := by
  let b := testRight j
  let T := testPeriod j
  have hs : Continuous (fun t => slope (t-T)) := slope_continuous.comp (continuous_id.sub continuous_const)
  have hc : Continuous ((Iic b).piecewise slope (fun t => slope (t-T))) := by
    apply slope_continuous.piecewise _ hs
    intro t ht
    have he : t=b := mem_singleton_iff.mp (frontier_Iic_subset b ht)
    subst t
    have ha : b-T = testLeft j := by dsimp only [b,T,testPeriod]; ring
    rw [ha]
    exact test_slope_matches j
  exact hc

theorem liftedSlope_bounds (j : ℕ) (t : ℝ) : 0 < liftedSlope j t ∧ liftedSlope j t < 2 := by
  unfold liftedSlope
  split <;> apply baseDatum_slope_bounds

/-- Actual value and derivative matching across the once-lifted interval. -/
theorem lifted_datum_shift (j : ℕ) {t : ℝ} (ht : t ∈ Icc (testLeft j) (testRight j)) :
    liftedBaseDatum j (t+testPeriod j)=baseDatum t+testTwist j ∧
      liftedSlope j (t+testPeriod j)=slope t := by
  by_cases h : t = testLeft j
  · subst t
    have he : testLeft j+testPeriod j=testRight j := by unfold testPeriod; ring
    rw [he]
    unfold liftedBaseDatum liftedSlope testTwist
    rw [if_pos le_rfl, if_pos le_rfl, test_slope_matches]
    exact ⟨by ring,rfl⟩
  · have hx : testRight j<t+testPeriod j := by
      have hlt := lt_of_le_of_ne ht.1 (Ne.symm h)
      unfold testPeriod
      linarith only [hlt]
    unfold liftedBaseDatum liftedSlope
    rw [if_neg (not_le_of_gt hx), if_neg (not_le_of_gt hx),add_sub_cancel_right]
    exact ⟨rfl,rfl⟩

#print axioms liftedBaseDatum_derivative
#print axioms lifted_datum_shift

end
end MumfordShah
