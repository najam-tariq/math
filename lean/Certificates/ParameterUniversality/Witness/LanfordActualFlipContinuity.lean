import Witness.LanfordActualFlipSlopes
import Witness.FlipNeutralPersistence

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def well := Icc (commonLeft:ℝ) (commonRight:ℝ)
def trialBox := trialBand ×ˢ well

theorem well_sub (x : ℝ) (hx : x∈well) : x∈Ioo (-1:ℝ) 1 ∧ x<0 := by
  have hn := hx.2.trans_lt (show (commonRight:ℝ)<0 by norm_num [commonRight])
  exact ⟨⟨(by norm_num [commonLeft] : (-1:ℝ)<(commonLeft:ℝ)).trans_le hx.1,hn.trans zero_lt_one⟩,hn⟩

def twiceMap (H : ℝ→ℝ→ℝ) (z : ℝ×ℝ) := H z.1 (H z.1 z.2)
def twiceMult (H : ℝ→ℝ→ℝ) (z : ℝ×ℝ) := deriv (H z.1) (H z.1 z.2)*deriv (H z.1) z.2

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn hc D

theorem actual_flip_continuity :
    ∀ᶠ n in atTop,
      let H := flipReturn g G c n
      let B := trialBand ×ˢ Ioo (-1:ℝ) 1
      ContinuousOn (fun z : ℝ×ℝ => H z.1 z.2) B ∧
      ContinuousOn (fun z : ℝ×ℝ => deriv (H z.1) z.2) B := by
  obtain ⟨_,_,hLift⟩ := actual_flip_jet_lifts g hp hn hc D
  let A := g.trialAmplitude c
  let B := trialBand ×ˢ Ioo (-1:ℝ) 1
  let T := fun z : ℝ×ℝ => (A z.1,z.2)
  have hA : ContinuousOn A trialBand := (g.trialAmplitude_extended hp hn hc).1.mono
    (Icc_subset_Icc (by norm_num) (by norm_num))
  have hT : ContinuousOn T B :=
    (hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn
  filter_upwards [hLift] with n h
  let U := fun t => finiteNormalizedTimeReturn G (n+32) (-t*((Real.sqrt g.lam)⁻¹)^n)
  have hBoth (z : ℝ×ℝ) (hz : z∈B) :
      ContinuousAt (fun z : ℝ×ℝ => U z.1 z.2) (T z) ∧
      ContinuousAt (fun z : ℝ×ℝ => deriv (U z.1) z.2) (T z) := by
    obtain ⟨P,hP,_⟩ := h z.1 hz.1
    exact smooth_lift_value_slope_continuous hP hz.2
  exact ⟨fun z hz => (hBoth z hz).1.comp_continuousWithinAt (f:=T) (hT z hz),
    fun z hz => (hBoth z hz).2.comp_continuousWithinAt (f:=T) (hT z hz)⟩

theorem actual_flip_moving_twice (z : ℝ×ℝ) (hz : z∈trialBox)
    (ns : ℕ→ℕ) (zs : ℕ→ℝ×ℝ) (hns : Tendsto ns atTop atTop)
    (hzs : Tendsto zs atTop (𝓝[trialBox] z)) :
    (∀ᶠ j in atTop, flipReturn g G c (ns j) (zs j).1 (zs j).2∈Ioo (0:ℝ) 1) ∧
    Tendsto (fun j => twiceMap (flipReturn g G c (ns j)) (zs j)) atTop
      (𝓝 (twiceMap (limitMap g) z)) ∧
    Tendsto (fun j => twiceMult (flipReturn g G c (ns j)) (zs j)) atTop
      (𝓝 (twiceMult (limitMap g) z)) := by
  have Hs : Tendsto (fun j => (zs j).1) atTop (𝓝[trialBand] z.1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_fst.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hzs).1,
        (tendsto_nhdsWithin_iff.mp hzs).2.mono (fun _ h => h.1)⟩
  have Hx : Tendsto (fun j => (zs j).2) atTop (𝓝 z.2) :=
    continuous_snd.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hzs).1
  have h0 := well_sub _ hz.2
  obtain ⟨hy,hdy⟩ := actual_flip_moving_C1 g hp hn hc D hz.1 h0.1 h0.2.ne hns Hs Hx
  have h1 : limitMap g z.1 z.2 ∈ Ioo (0:ℝ) 1 := reference_image_between_zero_one g hp hn hz.1 hz.2
  obtain ⟨hr,hdr⟩ := actual_flip_moving_C1 g hp hn hc D hz.1
    ⟨(by norm_num : (-1:ℝ)<0).trans h1.1,h1.2⟩ h1.1.ne' hns Hs hy
  exact ⟨hy.eventually (Ioo_mem_nhds h1.1 h1.2),hr,hdr.mul hdy⟩

theorem actual_flip_image_pos :
    ∀ᶠ n in atTop, ∀ z∈trialBox, flipReturn g G c n z.1 z.2 ∈ Ioo (0:ℝ) 1 :=
  compact_eventual_test (isCompact_Icc.prod isCompact_Icc)
    (fun z hz ns zs hns hzs => (actual_flip_moving_twice g hp hn hc D z hz ns zs hns hzs).1)

theorem actual_flip_twice_regular :
    ∀ᶠ n in atTop,
      let H := flipReturn g G c n
      ContinuousOn (twiceMap H) trialBox ∧ ContinuousOn (twiceMult H) trialBox ∧
      ∀ t∈trialBand, ∀ x∈well, HasDerivAt (fun y => twiceMap H (t,y)) (twiceMult H (t,x)) x := by
  obtain ⟨_,_,hD⟩ := actual_flip_spatial_second g hp hn hc D
  filter_upwards [actual_flip_continuity g hp hn hc D,actual_flip_image_pos g hp hn hc D,hD]
    with n hC hI hdiff
  let H := flipReturn g G c n
  let B := trialBand ×ˢ Ioo (-1:ℝ) 1
  have hsub : trialBox ⊆ B := fun z hz => ⟨hz.1,(well_sub _ hz.2).1⟩
  let Q := fun z : ℝ×ℝ => (z.1,H z.1 z.2)
  have hQ : ContinuousOn Q trialBox := continuous_fst.continuousOn.prodMk (hC.1.mono hsub)
  have hIn : MapsTo Q trialBox B := fun z hz =>
    ⟨hz.1, (by norm_num : (-1:ℝ)<0).trans (hI z hz).1, (hI z hz).2⟩
  refine ⟨hC.1.comp' (f:=Q) hQ hIn, (hC.2.comp' (f:=Q) hQ hIn).mul (hC.2.mono hsub),?_⟩
  intro t ht x hx
  have hdx : DifferentiableAt ℝ (H t) x := (hdiff t ht x (well_sub x hx).1).1
  have hdy : DifferentiableAt ℝ (H t) (H t x) := (hdiff t ht _ (hIn (x:=(t,x)) ⟨ht,hx⟩).2).1
  exact hdy.hasDerivAt.comp x hdx.hasDerivAt

#print axioms actual_flip_continuity
#print axioms actual_flip_moving_twice
#print axioms actual_flip_twice_regular
end
end FeigenbaumTangency.LanfordFlipBox
