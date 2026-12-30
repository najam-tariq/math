import Witness.LanfordActualFlipContinuity
import Witness.FlipSecantFactor

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn

private theorem limit_deriv (t : ℝ) (ht : t∈trialBand) (x : ℝ) (hx : x∈well) :
    HasDerivAt (fun y => twiceMap (limitMap g) (t,y)) (twiceMult (limitMap g) (t,x)) x := by
  have hX : |x|<1 := abs_lt.mpr (well_sub x hx).1
  have hY := reference_image_between_zero_one g hp hn ht hx
  have hy : |limitMap g t x|<1 := abs_lt.mpr ⟨(by norm_num : (-1:ℝ)<0).trans hY.1,hY.2⟩
  exact ((lanfordRealCoeffMap_analyticAt (g.orbit 32 t) hy.le).differentiableAt.hasDerivAt).comp x
    ((lanfordRealCoeffMap_analyticAt (g.orbit 32 t) hX.le).differentiableAt.hasDerivAt)

include hc D

theorem actual_finite_mark :
    ∀ᶠ n in atTop, RectangleMark (twiceMap (flipReturn g G c n)) (twiceMult (flipReturn g G c n))
      (14/100) (16/100) commonLeft commonRight := by
  let H := limitMap g
  let F := flipReturn g G c
  have hab : (14/100:ℝ)<16/100 := by norm_num
  have hlr : (commonLeft:ℝ)<(commonRight:ℝ) := by norm_num [commonLeft,commonRight]
  have hfaces (t : ℝ) (ht : t∈trialBand) :
      (commonLeft:ℝ)<twiceMap H (t,commonLeft) ∧ twiceMap H (t,commonRight)<(commonRight:ℝ) :=
    let h := reference_rectangle_faces g hp hn t ht
    ⟨h.1,h.2.1⟩
  have hneg (z : ℝ×ℝ) (hz : z∈trialBox) : twiceMult H z<1 := by
    have h := (reference_rectangle_faces g hp hn z.1 hz.1).2.2 z.2 hz.2
    exact (limit_deriv g hp hn z.1 hz.1 z.2 hz.2).deriv.symm.trans_lt h
  obtain ⟨⟨xL,hxL,hxLfix,hxLmult⟩,⟨xR,hxR,hxRfix,hxRmult⟩⟩ :=
    reference_endpoint_multiplier_signs g hp hn
  have hLJ : xL∈well := by
    have h : (commonLeft:ℝ) ≤ (leftRootLower:ℝ) ∧ (leftRootUpper:ℝ) ≤ (commonRight:ℝ) := by
      norm_num [commonLeft,commonRight,leftRootLower,leftRootUpper]
    exact ⟨h.1.trans hxL.1.le,hxL.2.le.trans h.2⟩
  have hRJ : xR∈well := by
    have h : (commonLeft:ℝ) ≤ (rightRootLower:ℝ) ∧ (rightRootUpper:ℝ) ≤ (commonRight:ℝ) := by
      norm_num [commonLeft,commonRight,rightRootLower,rightRootUpper]
    exact ⟨h.1.trans hxR.1.le,hxR.2.le.trans h.2⟩
  have hL : ∃ x∈well, twiceMap H (14/100,x)=x ∧ twiceMult H (14/100,x)< -1 := by
    refine ⟨xL,hLJ,?_,?_⟩
    · rw [show (14/100:ℝ)=(leftEnd:ℝ) by norm_num [leftEnd]]
      exact hxLfix
    · rw [←(limit_deriv g hp hn (14/100) (left_mem_Icc.mpr hab.le) xL hLJ).deriv,
        show (14/100:ℝ)=(leftEnd:ℝ) by norm_num [leftEnd]]
      exact hxLmult
  have hR : ∃ x∈well, twiceMap H (16/100,x)=x ∧ -1<twiceMult H (16/100,x) := by
    refine ⟨xR,hRJ,?_,?_⟩
    · rw [show (16/100:ℝ)=(rightEnd:ℝ) by norm_num [rightEnd]]
      exact hxRfix
    · rw [←(limit_deriv g hp hn (16/100) (right_mem_Icc.mpr hab.le) xR hRJ).deriv,
        show (16/100:ℝ)=(rightEnd:ℝ) by norm_num [rightEnd]]
      exact hxRmult
  have hreg := actual_flip_twice_regular g hp hn hc D
  have hTest := neutral_rectangle_persists (F:=fun n => twiceMap (F n)) (D:=fun n => twiceMult (F n))
    (R:=twiceMap H) (M:=twiceMult H) hab hlr (limit_deriv g hp hn) hfaces hneg hL hR hreg
    (fun z hz ns zs hns hzs => (actual_flip_moving_twice g hp hn hc D z hz ns zs hns hzs).2)
  exact hTest

/-- Every sufficiently deep normalized return, not just its limit,
has an exact two-cycle with multiplier −1 in the strict trial band. -/
theorem actual_finite_neutral_and_repelling :
    ∀ᶠ n in atTop, (∃ t∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
      let H := flipReturn g G c n t
      minimalPeriod H x=2 ∧ HasDerivAt (H^[2]) (-1) x) ∧
      ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ), ∃ μ : ℝ, μ< -1 ∧
        let H := flipReturn g G c n (14/100)
        minimalPeriod H x=2 ∧ HasDerivAt (H^[2]) μ x := by
  let F := flipReturn g G c
  have hab : (14/100:ℝ)<16/100 := by norm_num
  have hreg := actual_flip_twice_regular g hp hn hc D
  filter_upwards [actual_finite_mark g hp hn hc D,hreg,actual_flip_image_pos g hp hn hc D] with n hn' hr hpos
  have lift (t : ℝ) (ht' : t∈trialBand) (x : ℝ) (hx' : x∈well)
      (hfix : twiceMap (F n) (t,x)=x) :
      minimalPeriod (F n t) x=2 ∧ HasDerivAt ((F n t)^[2]) (twiceMult (F n) (t,x)) x := by
    let R := F n t
    have hper : IsPeriodicPt R 2 x := by
      change (R^[2]) x=x
      rw [iterate_succ_apply',iterate_one]
      exact hfix
    have hmin : minimalPeriod R x=2 := by
      have hp0 := hper.minimalPeriod_pos (by decide : 0<2)
      have hp2 := hper.minimalPeriod_le (by decide : 0<2)
      by_contra hne
      have h1 : minimalPeriod R x=1 := by omega
      have he := isPeriodicPt_minimalPeriod R x
      rw [h1] at he
      change (R^[1]) x=x at he
      rw [iterate_one] at he
      have hh : 0<R x := (hpos (t,x) ⟨ht',hx'⟩).1
      exact (well_sub x hx').2.not_ge (he ▸ hh.le)
    refine ⟨hmin,?_⟩
    rw [iterate_succ',iterate_one]
    exact hr.2.2 t ht' x hx'
  obtain ⟨X,_,hX,_,hL,_,t,ht,hM⟩ := hn'
  constructor
  · obtain ⟨hx,hfix,_⟩ := hX t (Ioo_subset_Icc_self ht)
    have hh := lift t (Ioo_subset_Icc_self ht) _ (Ioo_subset_Icc_self hx) hfix
    unfold F at hh
    rw [hM] at hh
    exact ⟨t,ht,_,hx,hh⟩
  · obtain ⟨hx,hfix,_⟩ := hX _ (left_mem_Icc.mpr hab.le)
    exact ⟨_,hx,_,hL,lift _ (left_mem_Icc.mpr hab.le) _ (Ioo_subset_Icc_self hx) hfix⟩

#print axioms actual_finite_mark

theorem actual_finite_neutral_two :
    ∀ᶠ n in atTop, ∃ t∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
      let H := flipReturn g G c n t
      minimalPeriod H x=2 ∧ HasDerivAt (H^[2]) (-1) x := by
  exact (actual_finite_neutral_and_repelling g hp hn hc D).mono (fun _ h => h.1)

#print axioms actual_finite_neutral_and_repelling
#print axioms actual_finite_neutral_two
end
end FeigenbaumTangency.LanfordFlipBox
