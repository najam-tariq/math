import Witness.AppendixAShape
import Witness.LanfordUniformTimeJet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Dynamics.PeriodicPts.Defs

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology

/-- A critical periodic point of a smooth Appendix A multiplier map
has zero return derivative and attracts a whole interval under the
return. This supplies stability at the certified centers themselves. -/
theorem AppendixAShape.superstable_center {f : ℝ→ℝ} {peak cutoff p : ℝ}
    (h : AppendixAShape f peak cutoff) {m : ℕ} (hm : 0< m)
    (hPer : IsPeriodicPt (fun x => p*f x) m peak) :
    HasDerivAt ((fun x => p*f x)^[m]) 0 peak ∧
      ∃ δ>0, ∀ x∈Metric.ball peak δ,
        Tendsto (fun n => (((fun y => p*f y)^[m])^[n]) x) atTop (𝓝 peak) := by
  let F := fun x => p*f x
  let R := F^[m]
  have hF : ContDiff ℝ shapeSmoothOrder F := contDiff_const.mul h.smooth
  have hIter (k : ℕ) : ContDiff ℝ shapeSmoothOrder (F^[k]) := by
    induction k with
    | zero => exact contDiff_id
    | succ k ih => simpa only [iterate_succ] using ih.comp hF
  have hMax : IsLocalMax f peak := by
    filter_upwards [Icc_mem_nhds h.peak_interior.1 h.peak_interior.2] with y hy
    by_cases he : y=peak
    · simp only [he,le_rfl]
    · exact (h.strict_peak y hy he).le.trans_eq h.peak_value.symm
  have hFpeak : HasDerivAt F 0 peak := by
    have hh := (h.smooth.differentiable (by simp [shapeSmoothOrder]) peak).hasDerivAt.const_mul p
    simpa only [hMax.deriv_eq_zero,mul_zero] using hh
  have hD : HasDerivAt R 0 peak := by
    have hmn : m=m-1+1 := by omega
    change HasDerivAt (F^[m]) 0 peak
    rw [hmn,iterate_succ]
    have hh := (hIter (m-1)).differentiable (by simp [shapeSmoothOrder]) (F peak)
    simpa only [zero_smul] using hh.hasDerivAt.scomp peak hFpeak
  have hRep : R peak=peak := hPer
  refine ⟨hD,?_⟩
  have hC := (hIter m).continuous_deriv (show (1:WithTop ℕ∞) ≤ shapeSmoothOrder from
    WithTop.coe_le_coe.mpr le_top)
  have hh : ∀ᶠ y in 𝓝 peak, ‖deriv R y‖ < (1:ℝ)/2 := by
    have hc : ContinuousAt (fun y => ‖deriv R y‖) peak := hC.continuousAt.norm
    have hSee : ∀ᶠ z : ℝ in 𝓝 ‖deriv R peak‖, z < (1:ℝ)/2 := by
      rw [hD.deriv,norm_zero]
      exact gt_mem_nhds (by norm_num)
    exact hc.tendsto.eventually hSee
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp hh
  let δ := d/2
  let I := Icc (peak-δ) (peak+δ)
  have hδ₀ : 0<δ := half_pos hd
  have hpI : peak∈I := ⟨by dsimp [δ]; linarith,by dsimp [δ]; linarith⟩
  have hBound (y : ℝ) (hy : y∈I) : |R y-peak|≤(1:ℝ)/2*|y-peak| := by
    have hdB (x : ℝ) (hx : x∈I) : ‖deriv R x‖≤(1:ℝ)/2 := by
      have hBall : x∈Metric.ball peak d := by
        rw [Metric.mem_ball,Real.dist_eq]
        have ha : |x-peak|≤δ := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
        exact ha.trans_lt (half_lt_self hd)
      exact (hδ hBall).le
    have hk := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hIter m).differentiable (by simp [shapeSmoothOrder]) x)
      hdB (convex_Icc _ _) hpI hy
    change ‖R y-R peak‖≤_ at hk
    simpa only [hRep,Real.norm_eq_abs] using hk
  have hRmap : MapsTo R I I := by
    intro y hy
    have hAy : |y-peak|≤δ := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have hh := (hBound y hy).trans (mul_le_mul_of_nonneg_left hAy (by norm_num))
    have hh' := abs_le.mp (hh.trans (show (1:ℝ)/2*δ≤δ by linarith only [hδ₀]))
    exact ⟨by linarith only [hh'.1],by linarith only [hh'.2]⟩
  refine ⟨δ,hδ₀,fun x hx => ?_⟩
  have hx' : x∈I := by
    rw [Metric.mem_ball,Real.dist_eq] at hx
    exact ⟨by linarith only [(abs_lt.mp hx).1],by linarith only [(abs_lt.mp hx).2]⟩
  have hSeq (n : ℕ) : |(R^[n]) x-peak|≤((1:ℝ)/2)^n*|x-peak| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ((hBound _ ((hRmap.iterate n) hx')).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by rw [pow_succ]; ring)
  have hPow : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hZero : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n*|x-peak|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hPow.mul_const |x-peak|
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hZero.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hSeq n).trans_lt hn

#print axioms AppendixAShape.superstable_center

/-- A center of exact positive period lies in an open physical multiplier
window with an attracting cycle of the same least period. The proof uses
the actual joint return map, rather than a label on the center. -/
theorem AppendixAShape.attracting_window_of_center {f : ℝ→ℝ} {peak cutoff p : ℝ}
    (h : AppendixAShape f peak cutoff) {m : ℕ} (hm : 0< m)
    (hPer : minimalPeriod (fun x => p*f x) peak=m) :
    ∃ δ>0, ∀ a∈Metric.ball p δ, ∃ x : ℝ,
      minimalPeriod (fun y => a*f y) x=m ∧
      |deriv ((fun y => a*f y)^[m]) x|<1 := by
  let F := fun a x => a*f x
  let R := fun k (z : ℝ×ℝ) => ((F z.1)^[k]) z.2
  have hK (k : ℕ) : ContDiff ℝ shapeSmoothOrder (R k) := by
    induction k with
    | zero => exact contDiff_snd
    | succ k ih =>
      have hS := contDiff_fst.mul (h.smooth.comp ih)
      change ContDiff ℝ shapeSmoothOrder (fun z : ℝ×ℝ => ((F z.1)^[k+1]) z.2)
      simpa only [iterate_succ_apply',R,F] using hS
  have hPx : IsPeriodicPt (F p) m peak := by rw [←hPer]; exact isPeriodicPt_minimalPeriod _ _
  have hFix : R m (p,peak)=peak := hPx
  obtain ⟨hD,_⟩ := h.superstable_center hm hPx
  let B := fun z : ℝ×ℝ => deriv (fun x => R m (z.1,x)) z.2
  have hB₀ : B (p,peak)=0 := hD.deriv
  have hB : Continuous B := by
    have he : B=planePartial (0,1) (R m) := by
      funext z
      simpa only [iteratedDeriv_one,iterate_one] using
        spaceSlice_iteratedDeriv_eq_planePartial (hK m) 1 z.1 z.2
    rw [he]
    exact (planePartial_smooth (hK m) (0,1)).continuous
  have hBnear : ∀ᶠ z in 𝓝 ((p,peak):ℝ×ℝ), |B z|<(1:ℝ)/2 := by
    have hh : ∀ᶠ y : ℝ in 𝓝 |B (p,peak)|, y<(1:ℝ)/2 := by
      rw [hB₀,abs_zero]
      exact gt_mem_nhds (by norm_num)
    exact hB.abs.continuousAt.tendsto.eventually hh
  have hShort (j : ℕ) (hj₀ : 0< j) (hj : j< m) :
      ∀ᶠ z in 𝓝 ((p,peak):ℝ×ℝ), R j z-z.2≠0 := by
    have hNZ : R j (p,peak)-peak≠0 := by
      intro hz
      have hjP : IsPeriodicPt (F p) j peak := sub_eq_zero.mp hz
      have he := hjP.minimalPeriod_le hj₀
      rw [hPer] at he
      exact hj.not_ge he
    have hh := (hK j).continuous.sub continuous_snd
    exact hh.continuousAt.eventually_ne hNZ
  have hShort' : ∀ᶠ z in 𝓝 ((p,peak):ℝ×ℝ),
      ∀ j∈Finset.Ioo 0 m, R j z-z.2≠0 :=
    (Filter.eventually_all_finset _).2 (fun j hj => hShort j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2)
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hBnear.and hShort')
  let e := d/2
  let J := Icc (peak-e) (peak+e)
  have he : 0< e := half_pos hd
  have hRect (a x : ℝ) (ha : a∈Metric.ball p d) (hx : x∈J) :
      |B (a,x)|<(1:ℝ)/2 ∧ ∀ j∈Finset.Ioo 0 m, R j (a,x)-x≠0 := by
    have hx' : dist x peak< d := by
      rw [Real.dist_eq]
      have hC : |x-peak|≤ e := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
      exact hC.trans_lt (half_lt_self hd)
    have hh : (a,x)∈Metric.ball (p,peak) d := by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp ha) hx'
    exact hδ hh
  have hx0 : peak∈J := ⟨by linarith only [he],by linarith only [he]⟩
  have hMapBound (x : ℝ) (hx : x∈J) : |R m (p,x)-peak|≤(1:ℝ)/2*|x-peak| := by
    have hD (y : ℝ) (hy : y∈J) : ‖deriv (fun t => R m (p,t)) y‖≤(1:ℝ)/2 := by
      rw [Real.norm_eq_abs]
      exact (hRect p y (Metric.mem_ball_self hd) hy).1.le
    have hC : ContDiff ℝ shapeSmoothOrder (fun y => R m (p,y)) :=
      (hK m).comp (contDiff_const.prodMk contDiff_id)
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hC.differentiable (by simp [shapeSmoothOrder]) x)
      hD (convex_Icc _ _) hx0 hx
    simpa only [hFix,Real.norm_eq_abs] using hh
  have hLR : peak-e≤ peak+e := by linarith only [he]
  have hl : 0< R m (p,peak-e)-(peak-e) := by
    have hh := hMapBound (peak-e) (left_mem_Icc.mpr hLR)
    rw [show peak-e-peak= -e by ring,abs_neg,abs_of_pos he] at hh
    linarith only [(abs_le.mp hh).1,he]
  have hr : R m (p,peak+e)-(peak+e)<0 := by
    have hh := hMapBound (peak+e) (right_mem_Icc.mpr hLR)
    rw [add_sub_cancel_left,abs_of_pos he] at hh
    linarith only [(abs_le.mp hh).2,he]
  have hSide (y : ℝ) : ContinuousAt (fun a => R m (a,y)-y) p :=
    (((hK m).continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const).continuousAt
  have hSl := (hSide (peak-e)).tendsto.eventually (lt_mem_nhds hl)
  have hSr := (hSide (peak+e)).tendsto.eventually (gt_mem_nhds hr)
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp (hSl.and hSr)
  refine ⟨min d ρ,lt_min hd hρ,fun a ha => ?_⟩
  have ha' : a∈Metric.ball p d := (Metric.ball_subset_ball (min_le_left _ _)) ha
  obtain ⟨hla,hra⟩ := hρ' ((Metric.ball_subset_ball (min_le_right _ _)) ha)
  have hC : ContinuousOn (fun x => R m (a,x)-x) J :=
    (((hK m).continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_id).continuousOn
  obtain ⟨x,hx,hRoot⟩ := intermediate_value_Icc' hLR hC
    (show (0:ℝ)∈Icc (R m (a,peak+e)-(peak+e)) (R m (a,peak-e)-(peak-e)) from ⟨hra.le,hla.le⟩)
  have hPer' : IsPeriodicPt (F a) m x := sub_eq_zero.mp hRoot
  have hlm : minimalPeriod (F a) x≤ m := hPer'.minimalPeriod_le hm
  refine ⟨x,hlm.antisymm ?_,(hRect a x ha' hx).1.trans (by norm_num)⟩
  by_contra! hlt
  have hnz := (hRect a x ha' hx).2 _ (Finset.mem_Ioo.mpr ⟨hPer'.minimalPeriod_pos hm,hlt⟩)
  exact hnz (sub_eq_zero.mpr (isPeriodicPt_minimalPeriod (F a) x))

#print axioms AppendixAShape.attracting_window_of_center

end FeigenbaumTangency
