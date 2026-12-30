import Witness.ShapeEndpointGluing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

set_option maxHeartbeats 1600000 in
/-- A repelling right fixed point at multiplier one persists
through a terminal interval of multipliers. The left strict line
bound excludes every other positive fixed point on the increasing
branch, and the decreasing branch has a unique fixed point. -/
theorem terminal_two_repelling_fixed_points {g : ℝ→ℝ} {peak m q : ℝ}
    (hg : ContDiff ℝ shapeSmoothOrder g) (_hp : 0 < peak) (hq : peak < q) (hq₁ : q < 1)
    (hm : 1 < m) (h0 : g 0=0) (hSlope0 : m < deriv g 0)
    (hLine : ∀ x∈Ioc 0 peak, m*x < g x)
    (hAnti : StrictAntiOn g (Icc peak 1))
    (hqfix : g q=q) (hqrep : deriv g q < -1) :
    ∃ cutoff∈Ioo (0:ℝ) 1, ∀ p∈Ioo cutoff 1,
      ∃ z∈Ioo peak 1, p*g z=z ∧ 1 < p*deriv g 0 ∧ p*deriv g z < -1 ∧
        ∀ x∈Icc (0:ℝ) 1, p*g x=x ↔ x=0 ∨ x=z := by
  let B := (1-deriv g q)/2
  have hB : 1 < B := by dsimp [B]; linarith only [hqrep]
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hmpos : 0 < m := zero_lt_one.trans hm
  have hder : Continuous (deriv g) := hg.continuous_deriv (by simp [shapeSmoothOrder])
  have hO : IsOpen {x : ℝ | deriv g x < -B} := isOpen_lt hder continuous_const
  have hqB : q∈{x : ℝ | deriv g x < -B} := by change deriv g q < -B; dsimp [B]; linarith only [hqrep]
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hO q hqB
  let r := min (R/2) (min ((q-peak)/2) ((1-q)/2))
  have hr : 0 < r := lt_min (half_pos hR) (lt_min (half_pos (sub_pos.mpr hq)) (half_pos (sub_pos.mpr hq₁)))
  let lo := q-r
  let hi := q+r
  have hlo : peak < lo := by
    have h := (min_le_right (R/2) (min ((q-peak)/2) ((1-q)/2))).trans (min_le_left _ _)
    change r≤(q-peak)/2 at h
    dsimp [lo]
    linarith only [h,hq]
  have hhi : hi < 1 := by
    have h := (min_le_right (R/2) (min ((q-peak)/2) ((1-q)/2))).trans (min_le_right _ _)
    change r≤(1-q)/2 at h
    dsimp [hi]
    linarith only [h,hq₁]
  have hloq : lo < q := sub_lt_self _ hr
  have hqhi : q < hi := lt_add_of_pos_right _ hr
  have hlh := hloq.trans hqhi
  have hBound (z : ℝ) (hz : z∈Icc lo hi) : deriv g z < -B := by
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq]
    have hAbs : |z-q|≤r := abs_le.mpr ⟨by linarith only [hz.1,show lo=q-r from rfl],
      by linarith only [hz.2,show hi=q+r from rfl]⟩
    exact hAbs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR))
  have hL : lo < g lo := by
    have h := hAnti ⟨hlo.le,hloq.le.trans hq₁.le⟩ ⟨hq.le,hq₁.le⟩ hloq
    rw [hqfix] at h
    exact hloq.trans h
  have hH : g hi < hi := by
    have h := hAnti ⟨hq.le,hq₁.le⟩ ⟨hq.le.trans hqhi.le,hhi.le⟩ hqhi
    rw [hqfix] at h
    exact h.trans hqhi
  let allowed : Set ℝ := {p | 1/m < p ∧ 1/B < p ∧ lo < p*g lo ∧ p*g hi < hi}
  have hOpen : IsOpen allowed := (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_const (continuous_id.mul continuous_const)).inter
        (isOpen_lt (continuous_id.mul continuous_const) continuous_const)))
  have hone : (1:ℝ)∈allowed := by
    change 1/m < 1 ∧ 1/B < 1 ∧ lo < 1*g lo ∧ 1*g hi < hi
    exact ⟨(div_lt_one hmpos).mpr hm,(div_lt_one hBpos).mpr hB,
      by simpa only [one_mul] using hL,by simpa only [one_mul] using hH⟩
  obtain ⟨u,hu,hU⟩ := Metric.isOpen_iff.mp hOpen 1 hone
  let cutoff := max (1/2) (1-u/2)
  have hcut0 : 0 < cutoff := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  have hcut1 : cutoff < 1 := max_lt (by norm_num) (by linarith only [hu])
  refine ⟨cutoff,⟨hcut0,hcut1⟩,fun p hp' => ?_⟩
  have hh : p∈allowed := by
    apply hU
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp'.2.le)]
    have h := (le_max_right (1/2:ℝ) (1-u/2)).trans_lt hp'.1
    linarith only [h,hu]
  obtain ⟨hM,hB',hl,hhi'⟩ := hh
  have hp0 : 0 < p := hcut0.trans hp'.1
  have hpm : 1 < p*m := (div_lt_iff₀ hmpos).mp hM
  have hpB : 1 < p*B := (div_lt_iff₀ hBpos).mp hB'
  let F (x : ℝ) := p*g x-x
  have hF : Continuous F := (continuous_const.mul hg.continuous).sub continuous_id
  obtain ⟨z,hz,hz0⟩ := (intermediate_value_Icc' hlh.le hF.continuousOn)
    (show 0∈Icc (F hi) (F lo) from ⟨(sub_neg.mpr hhi').le,(sub_pos.mpr hl).le⟩)
  have hz' : z∈Ioo peak 1 := ⟨hlo.trans_le hz.1,hz.2.trans_lt hhi⟩
  have hzf : p*g z=z := sub_eq_zero.mp hz0
  refine ⟨z,hz',hzf,hpm.trans (mul_lt_mul_of_pos_left hSlope0 hp0),?_,fun x hx => ?_⟩
  · have h := mul_lt_mul_of_pos_left (hBound z hz) hp0
    rw [mul_neg] at h
    linarith only [h,hpB]
  · constructor
    · intro hfix
      by_cases hx0 : x=0
      · exact Or.inl hx0
      right
      have hxPos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hxa : peak < x := by
        by_contra hn
        have hxP := (lt_mul_iff_one_lt_left hxPos).mpr hpm
        have hlg := mul_lt_mul_of_pos_left (hLine x ⟨hxPos,le_of_not_gt hn⟩) hp0
        rw [← mul_assoc,hfix] at hlg
        exact (not_lt_of_ge hxP.le) hlg
      rcases lt_trichotomy x z with h|h|h
      · have hAnti' := mul_lt_mul_of_pos_left (hAnti ⟨hxa.le,hx.2⟩ ⟨hz'.1.le,hz'.2.le⟩ h) hp0
        rw [hfix,hzf] at hAnti'
        exact False.elim ((not_lt_of_ge h.le) hAnti')
      · exact h
      · have hAnti' := mul_lt_mul_of_pos_left (hAnti ⟨hz'.1.le,hz'.2.le⟩ ⟨hxa.le,hx.2⟩ h) hp0
        rw [hfix,hzf] at hAnti'
        exact False.elim ((not_lt_of_ge h.le) hAnti')
    · rintro (rfl|rfl)
      · rw [h0,mul_zero]
      · exact hzf

/-- The interval in the printed concavity condition, taken as the
component of the small-slope set containing the maximum. -/
def appendixASmallSlope (g : ℝ→ℝ) (peak : ℝ) : Set ℝ :=
  connectedComponentIn (Ioo 0 1 ∩ {x | |deriv g x|<1}) peak

/-- Two slope fences keep the entire small-slope component inside
the interval where the second derivative is negative. -/
theorem appendixA_smallSlope_strictConcave {g : ℝ→ℝ} {l peak r : ℝ}
    (hg : Continuous g) (hp0 : 0 < peak) (hp1 : peak < 1) (hp : deriv g peak=0)
    (hl : l < peak) (hr : peak < r)
    (hL : 1≤|deriv g l|) (hR : 1≤|deriv g r|)
    (hSecond : ∀ x∈Ioo l r, deriv (deriv g) x < 0) :
    StrictConcaveOn ℝ (appendixASmallSlope g peak) g := by
  let S := appendixASmallSlope g peak
  have hOrd : OrdConnected S := isPreconnected_connectedComponentIn.ordConnected
  have hpS : peak∈S := mem_connectedComponentIn ⟨⟨hp0,hp1⟩,by simp [hp]⟩
  have hSub : S⊆Ioo l r := by
    intro x hx
    constructor
    · by_contra hh
      have hlS := hOrd.out hx hpS ⟨le_of_not_gt hh,hl.le⟩
      exact (not_lt_of_ge hL) ((connectedComponentIn_subset _ _ hlS).2)
    · by_contra hh
      have hrS := hOrd.out hpS hx ⟨hr.le,le_of_not_gt hh⟩
      exact (not_lt_of_ge hR) ((connectedComponentIn_subset _ _ hrS).2)
  exact strictConcaveOn_of_deriv2_neg' hOrd.convex hg.continuousOn (fun x hx => hSecond x (hSub hx))

/-- Actual shape conditions on the full original interval, for
real multipliers in the stated terminal interval. Smoothness is
stronger than the printed piecewise differentiability condition. -/
structure AppendixAShape (g : ℝ→ℝ) (peak cutoff : ℝ) : Prop where
  peak_interior : peak∈Ioo 0 1
  cutoff_interior : cutoff∈Ioo 0 1
  smooth : ContDiff ℝ shapeSmoothOrder g
  peak_value : g peak=1
  strict_peak : ∀ x∈Icc 0 1, x≠peak → g x<1
  left_zero : g 0=0
  right_zero : g 1=0
  interior_positive : ∀ x∈Ioo 0 1, 0<g x
  increasing : StrictMonoOn g (Icc 0 peak)
  decreasing : StrictAntiOn g (Icc peak 1)
  terminal_fixed : ∀ p∈Ioo cutoff 1, ∃ z∈Ioo peak 1,
    p*g z=z ∧ 1 < p*deriv g 0 ∧ p*deriv g z < -1 ∧
    ∀ x∈Icc (0:ℝ) 1, p*g x=x ↔ x=0 ∨ x=z
  small_slope_concave : ConcaveOn ℝ (appendixASmallSlope g peak) g

set_option maxHeartbeats 1600000 in
/-- Assemble the whole printed shape without moving the core
map, its critical point, or its terminal right fixed point. The
input fences and repulsion are properties of the retained core. -/
theorem AppendixAShapeCollars.extend_to_appendixA
    {f : ℝ→ℝ} {a b peak c d m l r q : ℝ} (H : AppendixAShapeCollars f a b peak c d m)
    (hm : 1 < m) (hq : q∈Ioo peak c) (hqfix : f q=q) (hqrep : deriv f q < -1)
    (hl₀ : b < l) (hl : l < peak) (hr : peak < r) (hr₀ : r < c)
    (hp : deriv f peak=0) (hL : 1≤|deriv f l|) (hR : 1≤|deriv f r|)
    (hSecond : ∀ x∈Ioo l r, deriv (deriv f) x < 0) :
    ∃ g cutoff, AppendixAShape g peak cutoff ∧ EqOn g f (Icc b c) := by
  obtain ⟨g,hg,hKeep,h0,h1,hPeak,hSlope,hLine,_,_,hInc,hDec,hPos,hStrict⟩ := H.extend
  have hp0 : 0<peak := H.left_inside.trans (H.left_width.trans H.left_peak)
  have hp1 : peak<1 := H.peak_right.trans (H.right_width.trans H.right_inside)
  have hSame (x : ℝ) (hx : x∈Ioo b c) : g =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_Ioo.mem_nhds hx)] with y hy
    exact hKeep (Ioo_subset_Icc_self hy)
  have hq' : q∈Ioo b c := ⟨H.left_peak.trans hq.1,hq.2⟩
  have hRep : deriv g q < -1 := by rwa [(hSame q hq').deriv_eq]
  have hFix : g q=q := (hKeep (Ioo_subset_Icc_self hq')).trans hqfix
  obtain ⟨cutoff,hCut,hTwo⟩ := terminal_two_repelling_fixed_points hg hp0 hq.1
    (hq.2.trans (H.right_width.trans H.right_inside)) hm h0 hSlope hLine hDec hFix hRep
  have hC := appendixA_smallSlope_strictConcave hg.continuous hp0 hp1
    (by rwa [(hSame peak ⟨H.left_peak,H.peak_right⟩).deriv_eq])
    hl hr
    (by rwa [(hSame l ⟨hl₀,hl.trans (hr.trans hr₀)⟩).deriv_eq])
    (by rwa [(hSame r ⟨hl₀.trans (hl.trans hr),hr₀⟩).deriv_eq])
    (fun x hx => by
      rw [(hSame x ⟨hl₀.trans hx.1,hx.2.trans hr₀⟩).deriv.deriv_eq]
      exact hSecond x hx)
  exact ⟨g,cutoff,⟨⟨hp0,hp1⟩,hCut,hg,hPeak,hStrict,h0,h1,hPos,hInc,hDec,hTwo,
    hC.concaveOn⟩,hKeep⟩

#print axioms terminal_two_repelling_fixed_points
#print axioms appendixA_smallSlope_strictConcave
#print axioms AppendixAShapeCollars.extend_to_appendixA

end
end FeigenbaumTangency
