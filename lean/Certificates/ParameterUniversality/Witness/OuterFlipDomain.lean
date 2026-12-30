import Witness.OuterFlipReference
import Witness.OuterFlipEdges
import Witness.LanfordOldBranchWindows

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def fullOldBand := Icc ((884:ℝ)/10000) lanfordDepth32High

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12)

include hp hn hLo hHi

/-- The adjacent entrance supplies both the missing low interval and
a little room for differentiating in a larger trial domain. -/
theorem outer_shift {s : ℝ} (hs : s∈Icc (883/10000:ℝ) (8923/100000)) :
    ∃ t∈lanfordExtendedCrossing, ∀ j : ℕ, g.orbit (j+1) s=g.orbit j t := by
  have hD (t : ℝ) (ht : t∈lanfordExtendedCrossing) : |g.seedCoord t|≤lanfordPhaseRadius :=
    ((g.extended_seed_preparation hp hn).2 t ⟨(by norm_num : (0:ℝ)≤2057/5000).trans ht.1,ht.2⟩).1
  have hk := g.seedSlope_neg hp hn
  have hl := g.previousAmplitude_bounds hk (hD (2057/5000) (by norm_num [lanfordExtendedCrossing]))
    (by norm_num)
  have hu := g.previousAmplitude_sharp hp hn (s:=(5:ℝ)/12) (by norm_num)
  have h₁ : g.previousAmplitude (2057/5000)≤ s := by
    have h' := mul_le_mul_of_nonneg_right hLo hl.1.le
    linarith only [hl.2.1,h',hs.1]
  have h₂ : s≤g.previousAmplitude (5/12) := by
    have hpos := (g.previousAmplitude_bounds hk (hD (5/12) (by norm_num [lanfordExtendedCrossing]))
      (by norm_num)).1
    have h' := mul_le_mul_of_nonneg_right hHi hpos.le
    linarith only [hu,h',hs.2]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (2057:ℝ)/5000≤5/12)
    (g.previousAmplitude_continuous hD) (show s∈Icc (g.previousAmplitude (2057/5000))
      (g.previousAmplitude (5/12)) from ⟨h₁,h₂⟩)
  rw [←he]
  exact ⟨t,ht,g.previousAmplitude_orbit hk.ne (hD t ht)⟩

theorem full_old_windows (j : ℕ) (hj : j<32) (s : ℝ)
    (hs : s∈Icc (883/10000:ℝ) (5/12)) :
    let H := lanfordRealCoeffMap (g.orbit j s)
    H 1<0 ∧ StrictOldReturnWindow H ∧
      EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (j+1) s)) (Icc (-1:ℝ) 1) := by
  rcases le_total s ((8923:ℝ)/100000) with h|h
  · obtain ⟨t,ht,he⟩ := outer_shift g hp hn hLo hHi ⟨hs.1,h⟩
    cases j with
    | zero =>
      have hP := lanford_prefix_twenty g hp hn s
        ⟨(by norm_num : (0:ℝ)≤883/10000).trans hs.1,hs.2⟩ 0 (by decide)
      refine ⟨hP.2.2.trans_lt (by norm_num),lanford_strict_real_window_of_ball hP.2.1,?_⟩
      intro y hy
      have hh := lanfordWeightedReturn_real_intertwines_forward
        (lanfordUnweight_domain_of_weighted_dist hP.2.1).forwardDomain (abs_le.mpr hy)
      exact hh.symm
    | succ i =>
      simp only [he]
      exact g.extended_reference_windows hp hn i (by omega) t ht
  · rcases le_total s ((2057:ℝ)/5000) with hh|hh
    · exact (lanford_full_bulk_reference g hp hn).1 j hj s ⟨h,hh⟩
    · exact g.extended_reference_windows hp hn j hj s ⟨hh,hs.2⟩

theorem low_outer_reference {s : ℝ} (hs : s∈Icc (884/10000:ℝ) (14/100)) :
    let H := limitMap g s
    H 1∈Ioo (-1:ℝ) 0 ∧ 0<H (H 1) ∧ OuterStrip true H := by
  rcases le_total s ((8923:ℝ)/100000) with h|h
  · obtain ⟨t,ht,he⟩ := outer_shift g hp hn hLo hHi
      ⟨(by norm_num : (883:ℝ)/10000≤884/10000).trans hs.1,h⟩
    unfold limitMap
    rw [show g.orbit 32 s=g.orbit 31 t from he 31]
    obtain ⟨hn1,hw,_⟩ := g.extended_reference_windows hp hn 31 (by decide) t ht
    have hw' := hw.2 1 (by norm_num) one_ne_zero
    rw [mul_one] at hw'
    exact ⟨⟨hw'.1.1,hn1⟩,hw'.2.1,shifted_strip ((g.extended_crossing_chords hp hn 11 (by decide)).1 t ht)⟩
  · have hw := (lanford_full_bulk_reference g hp hn).2 s
      ⟨h,hs.2.trans (by norm_num)⟩
    exact ⟨hw.1,hw.2.1.1,outer_repelling_reference g hp hn s (by
      norm_num; constructor <;> linarith only [h,hs.2])⟩

omit hLo hHi in
theorem high_outer_reference {s : ℝ} (hs : s∈Icc (16/100:ℝ) (2057/5000)) :
    OuterStrip false (limitMap g s) :=
  outer_attracting_reference g hp hn s (by norm_num; constructor <;> linarith only [hs.1,hs.2])

#print axioms outer_shift
#print axioms full_old_windows
#print axioms low_outer_reference
#print axioms high_outer_reference
end
end FeigenbaumTangency.LanfordFlipBox
