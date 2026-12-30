import Witness.InvariantReturnCollar
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

theorem spatial_analytic {G : ℝ→ℝ→ℝ} {z : ℝ×ℝ}
    (h : AnalyticAt ℝ (fun w : ℝ×ℝ => G w.1 w.2) z) :
    AnalyticAt ℝ (fun w : ℝ×ℝ => deriv (G w.1) w.2) z := by
  let F := fun w : ℝ×ℝ => G w.1 w.2
  let L := ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)
  have ha : AnalyticAt ℝ (L ∘ fderiv ℝ F) z := (L.analyticAt _).comp h.fderiv
  apply ha.congr
  filter_upwards [(isOpen_analyticAt ℝ F).mem_nhds h] with w hw
  have hf : AnalyticAt ℝ F w := hw
  have hder := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt w.2
    ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))
  exact hder.deriv.symm

theorem analytic_slice {G : ℝ→ℝ→ℝ} {t x : ℝ}
    (h : AnalyticAt ℝ (fun w : ℝ×ℝ => G w.1 w.2) (t,x)) :
    AnalyticAt ℝ (G t) x :=
  h.comp (f:=fun y : ℝ => (t,y)) (analyticAt_const.prod analyticAt_id)

/-- Persistence at a vanishing endpoint follows from the spatial derivative,
not from a positive lower bound on the function at the endpoint. -/
theorem positive_spatial_collar {U : ℝ→ℝ→ℝ}
    (ha : ∀ x∈Icc (0:ℝ) 1, AnalyticAt ℝ (fun z : ℝ×ℝ => U z.1 z.2) (0,x))
    (hz : ∀ t, U t 0=0)
    (hl : ∀ x∈Icc (0:ℝ) 1, x≤U 0 x) :
    ∃ δ>0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ x∈Icc (0:ℝ) (1+δ),
      AnalyticAt ℝ (U t) x ∧ (0<x → 0<U t x) := by
  let F := fun z : ℝ×ℝ => U z.1 z.2
  have h0 := ha 0 (by norm_num)
  have hD : 1≤deriv (U 0) 0 := by
    have hd := (analytic_slice h0).differentiableAt.hasDerivAt
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    rw [slope_def_field,hz,sub_zero,sub_zero,le_div_iff₀ hx.1,one_mul]
    exact hl x (Ioo_subset_Icc_self hx)
  have hn : ∀ᶠ z in 𝓝 ((0,0):ℝ×ℝ), AnalyticAt ℝ F z ∧ 0<deriv (U z.1) z.2 :=
    Filter.Eventually.and ((isOpen_analyticAt ℝ F).mem_nhds h0)
      ((spatial_analytic h0).continuousAt.tendsto.eventually (lt_mem_nhds (zero_lt_one.trans_le hD)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  let A := {z : ℝ×ℝ | AnalyticAt ℝ F z ∧ (0<z.2 → 0<F z)}
  have hIn : ({0}:Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ interior A := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht
    subst t
    change x∈Icc (0:ℝ) 1 at hx
    apply mem_interior_iff_mem_nhds.mpr
    rcases hx.1.eq_or_lt with h|h
    · subst x
      filter_upwards [Metric.ball_mem_nhds ((0,0):ℝ×ℝ) hε] with z hz'
      refine ⟨(hball hz').1,fun hpos => ?_⟩
      have hall (y : ℝ) (hy : y∈Icc 0 z.2) :
          AnalyticAt ℝ (U z.1) y ∧ 0<deriv (U z.1) y := by
        have hh : (z.1,y)∈Metric.ball ((0,0):ℝ×ℝ) ε := by
          rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
            abs_of_nonneg hy.1]
          rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
            abs_of_pos hpos] at hz'
          exact max_lt (max_lt_iff.mp hz').1 (hy.2.trans_lt (max_lt_iff.mp hz').2)
        exact ⟨analytic_slice (hball hh).1,(hball hh).2⟩
      have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 z.2)
        (f:=U z.1) (fun y hy => (hall y hy).1.continuousAt.continuousWithinAt)
        (fun y hy => (hall y (interior_subset hy)).2)
      exact (hz z.1).symm.trans_lt (hm (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos)
    · filter_upwards [(isOpen_analyticAt ℝ F).mem_nhds (ha _ hx),
        (ha _ hx).continuousAt.tendsto.eventually (lt_mem_nhds (h.trans_le (hl _ hx)))]
        with z hz' hp
      exact ⟨hz',fun _ => hp⟩
  obtain ⟨T,V,hT,hV,ht,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hIn
  obtain ⟨δ,hδ,hδV⟩ := exists_Icc_collar_subset_open zero_le_one hV hv
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hT.mem_nhds (ht (mem_singleton _))] with t htm x hx
  have h : (t,x)∈A := interior_subset (hsub (show (t,x)∈T ×ˢ V from
    ⟨htm,hδV ⟨by linarith only [hx.1,hδ],hx.2⟩⟩))
  exact ⟨analytic_slice h.1,h.2⟩

#print axioms spatial_analytic
#print axioms positive_spatial_collar
end
end FeigenbaumTangency.LanfordFlipBox
