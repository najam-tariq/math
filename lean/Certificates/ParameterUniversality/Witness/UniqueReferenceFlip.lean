import Witness.FlipMovingLimit
import Witness.UniquePositiveContact

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def flipInterval := Icc (14/100:ℝ) (16/100)
def flipWell := Icc (commonLeft:ℝ) (commonRight:ℝ)

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)

include hp hn

set_option maxHeartbeats 650000 in
theorem reference_flip_secants {X : ℝ→ℝ} (hX : ContinuousOn X flipInterval)
    (hcycle : ∀ t∈flipInterval,
      let H := lanfordRealCoeffMap (g.orbit 32 t)
      X t∈flipWell ∧ H (H (X t))=X t)
    {s : ℝ} (hs : s∈Ioo (14/100:ℝ) (16/100))
    (hflip : twiceSlope (g.orbit 32 s) (X s)= -1) :
    ∀ᶠ t in 𝓝[≠] s, (1:ℝ)/20<slope (fun r => twiceSlope (g.orbit 32 r) (X r)) s t := by
  have hsI := Ioo_subset_Icc_self hs
  have hI : flipInterval∈𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hQ := (reference_orbit_continuous g hp hn).continuousAt hI
  have hx := (hcycle s hsI).1
  have hx' : |X s|<1 := by
    rw [abs_lt]
    exact ⟨lt_of_lt_of_le (by norm_num [commonLeft]) hx.1,
      lt_of_le_of_lt hx.2 (by norm_num [commonRight])⟩
  have hy := reference_image_between_zero_one g hp hn hsI hx
  have hy' := abs_lt.mpr ⟨(by norm_num : (-1:ℝ)<0).trans hy.1,hy.2⟩
  have hnear : ∀ᶠ t in 𝓝 s,
      lanfordRealCoeffMap (g.orbit 32 t) (lanfordRealCoeffMap (g.orbit 32 t) (X t))=X t :=
    Eventually.mono hI (fun t ht => (hcycle t ht).2)
  have hsub : 𝓝[≠] s ≤ 𝓝[flipInterval] s := by rw [nhdsWithin_eq_nhds.mpr hI]; exact nhdsWithin_le_nhds
  obtain ⟨M,hM⟩ := reference_chords_bounded g hp hn s
  have hbound : ∀ᶠ t in 𝓝[≠] s, ‖slope (g.orbit 32) s t‖≤M := by
    filter_upwards [hM.filter_mono hsub,self_mem_nhdsWithin] with t ht hne
    exact ht hne
  have hlim := moving_slope_limit hQ (hX.continuousAt hI) hx' hy' hnear hflip ⟨M,hbound⟩
  filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/20<0)),
    (reference_contact_chords g hp hn hsI).filter_mono hsub,self_mem_nhdsWithin]
    with t he ht hne
  exact (show ∀ u v : ℝ, -(1:ℝ)/20<u-v → 1/10<v → 1/20<u by
    intro u v h1 h2; linarith only [h1,h2]) _ _ he (ht hne _ hx)

set_option maxHeartbeats 950000 in
/-- A single neutral parameter in the checked amplitude interval and
a quantitative local secant bound, for the actual limiting cycle. -/
theorem unique_reference_flip :
    let H := fun t => lanfordRealCoeffMap (g.orbit 32 t)
    ∃ X : ℝ→ℝ, ContinuousOn X flipInterval ∧
      (∀ t∈flipInterval, X t∈flipWell ∧ minimalPeriod (H t) (X t)=2 ∧
        ∀ y∈flipWell, H t (H t y)=y → y=X t) ∧
      let M := fun t => twiceSlope (g.orbit 32 t) (X t)
      ContinuousOn M flipInterval ∧
      ∃ s∈Ioo (14/100:ℝ) (16/100), M s= -1 ∧
        (∀ t∈flipInterval, M t= -1 → t=s) ∧
        ∀ᶠ t in 𝓝[≠] s, (1:ℝ)/20<slope M s t := by
  intro H
  obtain ⟨X,hX,hfix,hC,hL,hR,s,hs,he⟩ := reference_continuous_mark g hp hn
  let M := fun t => twiceSlope (g.orbit 32 t) (X t)
  have hM (t : ℝ) (ht : t∈flipInterval) :
      M t=deriv (fun y => H t (H t y)) (X t) := by
    have hx := (hfix t ht).1
    have hx' : |X t|<1 := abs_lt.mpr
      ⟨lt_trans (by norm_num [commonLeft]) hx.1,lt_trans hx.2 (by norm_num [commonRight])⟩
    have hy := reference_image_between_zero_one g hp hn ht (Ioo_subset_Icc_self hx)
    have hy' := abs_lt.mpr ⟨(by norm_num : (-1:ℝ)<0).trans hy.1,hy.2⟩
    exact (((lanfordRealCoeffMap_analyticAt _ hy'.le).differentiableAt.hasDerivAt).comp (X t)
      ((lanfordRealCoeffMap_analyticAt _ hx'.le).differentiableAt.hasDerivAt)).deriv.symm
  have hMC : ContinuousOn M flipInterval := hC.congr (fun t ht => hM t ht)
  have hsec (t : ℝ) (ht : t∈Ioo (14/100:ℝ) (16/100)) (hmt : M t= -1) :
      ∀ᶠ y in 𝓝[≠] t, (1:ℝ)/20<slope M t y :=
    reference_flip_secants g hp hn hX (fun u hu =>
      ⟨Ioo_subset_Icc_self (hfix u hu).1,(hfix u hu).2.1⟩) ht hmt
  have hms : M s= -1 := (hM s (Ioo_subset_Icc_self hs)).trans he
  refine ⟨X,hX,?_,hMC,s,hs,hms,?_,hsec s hs hms⟩
  · intro t ht
    obtain ⟨hx,hp2,hu⟩ := hfix t ht
    refine ⟨Ioo_subset_Icc_self hx,?_,hu⟩
    have h2 : IsPeriodicPt (H t) 2 (X t) := hp2
    have hl := h2.minimalPeriod_pos (by decide : 0<2)
    have hu' := h2.minimalPeriod_le (by decide : 0<2)
    have hne : minimalPeriod (H t) (X t)≠1 := by
      intro h1
      have hEq : H t (X t)=X t := minimalPeriod_eq_one_iff_isFixedPt.mp h1
      have hneg := hx.2.trans (by norm_num [commonRight] : (commonRight:ℝ)<0)
      exact hneg.not_ge (hEq ▸ (reference_image_between_zero_one g hp hn ht (Ioo_subset_Icc_self hx)).1.le)
    omega
  · intro t ht hmt
    have hti : t∈Ioo (14/100:ℝ) (16/100) := by
      refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
      · intro e
        have hh := (hM t ht).symm.trans hmt
        subst t
        exact hL.ne hh
      · intro e
        have hh := (hM t ht).symm.trans hmt
        subst t
        exact hR.ne' hh
    exact unique_positive_contact hMC (fun r hr hmr =>
      (hsec r hr hmr).mono fun _ e => (by norm_num : (0:ℝ)<1/20).trans e) hti hs hmt hms

#print axioms reference_flip_secants
#print axioms unique_reference_flip
end
end FeigenbaumTangency.LanfordFlipBox
