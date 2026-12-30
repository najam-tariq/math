import NT.MultilinearAlgebra.RealEigenvectors.CorrectedConvergence
import NT.MultilinearAlgebra.RealEigenvectors.Stationarity

open Filter Set ContinuousLinearMap
open scoped Topology BigOperators

namespace Qi.RealConstruction

theorem transportChart_ne_zero (i : Fin 3) (z : ChartVec i) : transportChart i z ≠ 0 := by
  have hn := homogeneous_twist_norm archivedAngle.eval (chartIn i z)
  change dot (transportChart i z) (transportChart i z)=_ at hn
  intro e
  have hp := dot_self_pos (chartIn_ne_zero i z)
  rw [e] at hn
  rw [← hn] at hp
  simp [dot] at hp

theorem transportedScore_chart_smooth (i : Fin 3) :
    ContDiff ℝ ⊤ (transportedScore ∘ transportChart i) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (smooth_transportedScore (transportChart_ne_zero i z)).comp z (smooth_transportChart i z)

theorem correctedQuotient_chart_smooth (i : Fin 3) {m : ℕ} (hm : Even m) :
    ContDiff ℝ 2 (correctedQuotient m ∘ transportChart i) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (correctedQuotient_smooth hm (transportChart_ne_zero i z)).comp z
      ((smooth_transportChart i z).of_le le_top)

theorem correctedQuotient_chart_uniform_c2 (i : Fin 3) {s : Set (ChartVec i)} (hs : IsCompact s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in evenOrders, ∀ x ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k
        (fun y => transportedScore (transportChart i y)-correctedQuotient m (transportChart i y)) x‖ < ε := by
  let T := transportChart i
  have hT (z : ChartVec i) : ContDiffAt ℝ 2 T z := (smooth_transportChart i z).of_le le_top
  have hc : Continuous T := continuous_iff_continuousAt.mpr fun z => (hT z).continuousAt
  have hzero : (0 : R3) ∉ T '' s := by
    rintro ⟨z,_,hz⟩
    exact transportChart_ne_zero i z hz
  obtain ⟨D,hD,hTb⟩ := compact_local_derivative_bound hs (fun z _ => hT z)
  have hDp := zero_lt_one.trans_le hD
  let δ := ε/(4*D^2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hEven : ∀ᶠ m in evenOrders, Even m := eventually_evenOrders.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [correctedQuotient_uniform_c2_on_compact (hs.image hc) hzero hδ,hEven]
    with m hm hmEven z hz k hk
  let f := fun x => transportedScore x-correctedQuotient m x
  have hne := transportChart_ne_zero i z
  have hf : ContDiffAt ℝ 2 f (T z) := ((smooth_transportedScore hne).of_le le_top).sub
    (correctedQuotient_smooth hmEven hne)
  have h := norm_jet_comp_two (hT z) hf hδ.le hD hk
    (fun j hj => (hm (T z) (mem_image_of_mem T hz) j hj).le) (fun j _ hj => hTb z hz j hj)
  apply h.trans_lt
  have he : 2*δ*D^2=ε/2 := by
    dsimp [δ]
    field_simp [hDp.ne']
    ring
  rw [he]
  exact half_lt_self hε

private noncomputable def directionReadout (i : Fin 3) :
    (ChartVec i →L[ℝ] ℝ) →L[ℝ] ChartVec i :=
  pi fun j => ContinuousLinearMap.apply ℝ ℝ (chartDirection j)

private theorem chartDirection_norm_le {i : Fin 3} (j : ChartIndex i) :
    ‖chartDirection j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  by_cases h : k=j <;> simp [chartDirection,h]

private theorem directionReadout_norm (i : Fin 3) (B : ChartVec i →L[ℝ] ℝ) :
    ‖directionReadout i B‖ ≤ ‖B‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖B (chartDirection j)‖ ≤ ‖B‖
  simpa only [mul_one] using (B.le_opNorm (chartDirection j)).trans
    (mul_le_mul_of_nonneg_left (chartDirection_norm_le j) (norm_nonneg B))

theorem reference_chart_hessian_lower (i : Fin 3) (z : ChartVec i) :
    2*‖z‖ ≤ ‖fderiv ℝ (fderiv ℝ (transportedScore ∘ transportChart i)) 0 z‖ := by
  let G := fderiv ℝ (transportedScore ∘ transportChart i)
  let L := directionReadout i
  have h : chartGradient i=L ∘ G := by
    funext y j
    exact chartGradient_eq_fderiv y j
  have hc : ContDiff ℝ 1 G := (transportedScore_chart_smooth i).fderiv_right (m := 1) (by simp)
  have hg : DifferentiableAt ℝ G (0 : ChartVec i) := hc.differentiable (by norm_num) _
  have he : chartHessian i = L.comp (fderiv ℝ G (0 : ChartVec i)) := by
    rw [← (chartGradient_derivative i).fderiv,h,fderiv_comp _ L.differentiableAt hg,L.fderiv]
  have hdel := chartHessian_lower i z
  rw [he,ContinuousLinearMap.comp_apply] at hdel
  exact hdel.trans (directionReadout_norm i _)

theorem correctedQuotient_chart_hessian_close (i : Fin 3) {s : Set (ChartVec i)} (hs : IsCompact s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in evenOrders, ∀ x ∈ s,
      ‖fderiv ℝ (fderiv ℝ (transportedScore ∘ transportChart i)) x -
        fderiv ℝ (fderiv ℝ (correctedQuotient m ∘ transportChart i)) x‖ < ε := by
  have hEven : ∀ᶠ m in evenOrders, Even m := eventually_evenOrders.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [correctedQuotient_chart_uniform_c2 i hs hε,hEven] with m h hm x hx
  let f := transportedScore ∘ transportChart i
  let g := correctedQuotient m ∘ transportChart i
  have hf : ContDiff ℝ 2 f := (transportedScore_chart_smooth i).of_le le_top
  have hg : ContDiff ℝ 2 g := correctedQuotient_chart_smooth i hm
  have he : fderiv ℝ (fun y => f y-g y) = fun y => fderiv ℝ f y-fderiv ℝ g y := by
    funext y
    exact fderiv_fun_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hgd := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hk := h x hx 2 (by norm_num)
  change ‖iteratedFDeriv ℝ 2 (fun y => f y-g y) x‖ < ε at hk
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,he,fderiv_fun_sub hfd hgd] at hk
  exact hk

private abbrev ChartHessianSpace (i : Fin 3) := ChartVec i →L[ℝ] (ChartVec i →L[ℝ] ℝ)

private theorem chartHessian_dist_eq_norm (i : Fin 3) (a b : ChartHessianSpace i) :
    dist a b=‖a-b‖ :=
  dist_eq_norm a b

/-- On one fixed small convex neighborhood of each centre, the corrected
chart derivative has at most one zero, uniformly for all large even orders. -/
theorem correctedQuotient_chart_injective_near_center (i : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in evenOrders,
      InjOn (fderiv ℝ (correctedQuotient m ∘ transportChart i)) (Metric.closedBall 0 r) := by
  let f := transportedScore ∘ transportChart i
  let H : ChartVec i → ChartHessianSpace i := fderiv ℝ (fderiv ℝ f)
  have hH : Continuous H := by
    have hf := transportedScore_chart_smooth i
    exact ((hf.fderiv_right (m := 2) (by simp)).fderiv_right (m := 0) (by norm_num)).continuous
  have hnear : ∀ᶠ z in 𝓝 (0 : ChartVec i), ‖H z-H 0‖ < 1/2 := by
    have he : Metric.ball (H 0) (1/2) ∈ 𝓝 (H 0) := Metric.ball_mem_nhds (H 0) (show (0:ℝ) < 1/2 by norm_num)
    have hp : ∀ᶠ z in 𝓝 (0 : ChartVec i), H z ∈ Metric.ball (H 0) (1/2) :=
      hH.continuousAt (x := (0 : ChartVec i)) he
    refine hp.mono fun z hz => ?_
    rw [Metric.mem_ball] at hz
    have hd := chartHessian_dist_eq_norm i (H z) (H 0)
    rw [hd] at hz
    exact hz
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hnear
  have hc : IsCompact (Metric.closedBall (0 : ChartVec i) (r/2)) := isCompact_closedBall _ _
  have hEven : ∀ᶠ m in evenOrders, Even m := eventually_evenOrders.mpr (Eventually.of_forall fun _ h => h)
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [correctedQuotient_chart_hessian_close i hc (show (0:ℝ) < 1/2 by norm_num),hEven]
    with m hm hmEven
  let G := fderiv ℝ (correctedQuotient m ∘ transportChart i)
  have hG := (correctedQuotient_chart_smooth i hmEven).fderiv_right (m := 1) (by norm_num)
  apply Qi.injective_on_convex_of_derivative_close (convex_closedBall _ _) (H 0)
    (ε := 1) (σ := 2) (by norm_num) (reference_chart_hessian_lower i)
    (dg := fderiv ℝ G)
  · intro z _
    exact ((hG.differentiable (by norm_num) z).hasFDerivAt).hasFDerivWithinAt
  · intro z hz
    have hz' : z ∈ Metric.ball (0 : ChartVec i) r :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr))
    have hu : ‖H z-H 0‖ < 1/2 := hR hz'
    have hv : ‖H z-fderiv ℝ G z‖ < 1/2 := hm z hz
    calc
      _ = ‖(fderiv ℝ G z-H z)+(H z-H 0)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ G z-H z‖+‖H z-H 0‖ := norm_add_le (fderiv ℝ G z-H z) (H z-H 0)
      _ ≤ 1 := by rw [norm_sub_rev (fderiv ℝ G z)]; linarith

#print axioms correctedQuotient_chart_uniform_c2
#print axioms reference_chart_hessian_lower
#print axioms correctedQuotient_chart_injective_near_center

end Qi.RealConstruction
