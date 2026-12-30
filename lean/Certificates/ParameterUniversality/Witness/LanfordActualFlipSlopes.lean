import Witness.LanfordActualFlipSpatialSecond
import Witness.FlipCompactSlopeTransfer

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter
open scoped Topology
noncomputable section

def trialBand := Icc (14/100:ℝ) (16/100)
def flipReturn {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (G : ℝ→ℝ→ℝ) (c : ℝ) (n : ℕ) (s : ℝ) :=
  finiteNormalizedTimeReturn G (n+32) (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n)

def limitMap {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p) (s : ℝ) :=
  lanfordRealCoeffMap (g.orbit 32 s)

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn hc D

theorem actual_uniform_flip_slopes {a b u v : ℝ} (ha : a≤u) (hb : v<b)
    (hOld : Icc a b⊆Ioo (-1:ℝ) 1) (hAway : ∀ x∈Icc a b, x≠0) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈trialBand, ∀ x∈Icc u v,
      |deriv (flipReturn g G c n s) x - deriv (limitMap g s) x|≤ε := by
  obtain ⟨C,hC,hD⟩ := actual_flip_spatial_second g hp hn hc D
  have hG : ∀ s∈trialBand, ∀ x∈Icc a b, DifferentiableAt ℝ (limitMap g s) x :=
    fun s _ x hx => (lanfordRealCoeffMap_analyticAt (g.orbit 32 s)
      (abs_lt.mpr (hOld hx)).le).differentiableAt
  let B := trialBand ×ˢ Icc a b
  let P := fun z : ℝ×ℝ => (g.orbit 32 z.1,z.2)
  let U : Set (WienerCoeffs×ℝ) := {z | |z.2|<1}
  have hP : ContinuousOn P B :=
    ((reference_orbit_continuous g hp hn).comp continuous_fst.continuousOn
      (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn
  have hSlope : ContinuousOn (fun z : WienerCoeffs×ℝ => deriv (lanfordRealCoeffMap z.1) z.2) U :=
    fun z hz => (lanford_coefficient_slope_joint_continuousAt z.1 hz).continuousWithinAt
  refine uniform_slopes_of_compact_reference (I:=trialBand) (F:=flipReturn g G c)
    isCompact_Icc ha hb (zero_le_one.trans hC)
    (actual_uniform_on_flip_rectangle g hp hn hc D isCompact_Icc hOld hAway) ?_ hG
    (hSlope.comp' (f:=P) hP (fun _ hz => abs_lt.mpr (hOld hz.2)))
  filter_upwards [hD] with n h s hs x hx
  exact h s hs x (hOld hx)

/-- The approximants converge with their spatial derivatives even
when both the amplitude and the evaluation point vary with depth. -/
theorem actual_flip_moving_C1 {s x : ℝ} (hs : s∈trialBand)
    (hx : x∈Ioo (-1:ℝ) 1) (hx0 : x≠0)
    {ns : ℕ→ℕ} {ss xs : ℕ→ℝ}
    (hns : Tendsto ns atTop atTop) (hss : Tendsto ss atTop (𝓝[trialBand] s))
    (hxs : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun j => flipReturn g G c (ns j) (ss j) (xs j)) atTop (𝓝 (limitMap g s x)) ∧
    Tendsto (fun j => deriv (flipReturn g G c (ns j) (ss j)) (xs j)) atTop
      (𝓝 (deriv (limitMap g s) x)) := by
  obtain ⟨a,b,_,hnh,hI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (show Ioo (-1:ℝ) 1 ∩ ({0}:Set ℝ)ᶜ ∈ 𝓝 x from
      inter_mem (Ioo_mem_nhds hx.1 hx.2) (isOpen_compl_singleton.mem_nhds hx0))
  have ⟨ha,hb⟩ : x∈Ioo a b := by rw [←interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hnh
  obtain ⟨v,hv,hvb⟩ := exists_between hb
  have hOld : Icc a b⊆Ioo (-1:ℝ) 1 := fun _ hy => (hI hy).1
  have hAway : ∀ y∈Icc a b, y≠0 := fun _ hy => (hI hy).2
  have hPair := ((reference_orbit_continuous g hp hn s hs).tendsto.comp hss).prodMk_nhds hxs
  have hvlim := (lanford_coefficient_map_joint_continuousAt (g.orbit 32 s)
    (abs_lt.mpr hx)).tendsto.comp hPair
  have hdlim := (lanford_coefficient_slope_joint_continuousAt (g.orbit 32 s)
    (abs_lt.mpr hx)).tendsto.comp hPair
  have hsIn := (tendsto_nhdsWithin_iff.mp hss).2
  have hxIn : ∀ᶠ j in atTop, xs j∈Icc a v := hxs.eventually (Icc_mem_nhds ha hv)
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hv0 := actual_uniform_on_flip_rectangle g hp hn hc D isCompact_Icc hOld hAway _ (half_pos hε)
    filter_upwards [hns.eventually hv0,hsIn,hxIn,Metric.tendsto_nhds.mp hvlim _ (half_pos hε)]
      with j hj hs' hx' ht
    have he : dist (flipReturn g G c (ns j) (ss j) (xs j)) (limitMap g (ss j) (xs j))≤ε/2 := by
      rw [Real.dist_eq]
      exact hj _ hs' _ (Icc_subset_Icc_right hvb.le hx')
    exact (dist_triangle _ (limitMap g (ss j) (xs j)) _).trans_lt
      ((add_lt_add_of_le_of_lt he ht).trans_eq (add_halves ε))
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hd0 := actual_uniform_flip_slopes g hp hn hc D le_rfl hvb hOld hAway _ (half_pos hε)
    filter_upwards [hns.eventually hd0,hsIn,hxIn,Metric.tendsto_nhds.mp hdlim _ (half_pos hε)]
      with j hj hs' hx' ht
    have he : dist (deriv (flipReturn g G c (ns j) (ss j)) (xs j))
        (deriv (limitMap g (ss j)) (xs j))≤ε/2 := by
      rw [Real.dist_eq]
      exact hj _ hs' _ hx'
    exact (dist_triangle _ (deriv (limitMap g (ss j)) (xs j)) _).trans_lt
      ((add_lt_add_of_le_of_lt he ht).trans_eq (add_halves ε))

#print axioms actual_uniform_flip_slopes
#print axioms actual_flip_moving_C1
end
end FeigenbaumTangency.LanfordFlipBox
