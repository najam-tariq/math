import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Metric
open scoped Topology
noncomputable section

/-- The principal log is Lipschitz throughout the actual
near-one disk occupied by the slow multipliers. -/
theorem near_one_log_lipschitz {x y : ℂ} (hx : ‖x-1‖ ≤ 5/32) (hy : ‖y-1‖ ≤ 5/32) :
    ‖Complex.log x-Complex.log y‖ ≤ 2*‖x-y‖ := by
  have ha : ‖x-y‖ ≤ 5/16 := by
    rw [show x-y=(x-1)-(y-1) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by norm_num))
  have hb : ‖(x-y)/y‖ ≤ (32/27)*‖x-y‖ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
      (slow_multiplier_lower hy)).trans_eq (by ring)
  have he := norm_add_le (Complex.log x-Complex.log y-(x-y)/y) ((x-y)/y)
  rw [sub_add_cancel] at he
  have hc := (add_le_add (near_one_log_quadratic hy hx) hb)
  have hm := mul_le_mul_of_nonneg_right ha (norm_nonneg (x-y))
  exact he.trans (hc.trans (by nlinarith))

private theorem strip_log_diff_le {s : ℝ} {n m : StripFunction s}
    (hn : ∀ z, ‖n z-1‖ ≤ 5/32) (hm : ∀ z, ‖m z-1‖ ≤ 5/32) :
    ‖stripSlowLog n hn-stripSlowLog m hm‖ ≤ 2*‖n-m‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  rw [BoundedContinuousFunction.sub_apply,stripSlowLog_apply,stripSlowLog_apply]
  exact (near_one_log_lipschitz (hn z) (hm z)).trans
    (mul_le_mul_of_nonneg_left ((n-m).norm_coe_le_norm z) (by norm_num))

/-- Continuity of the chosen bounded slow graph when the four
entries of the actual normal block converge. No phase-by-phase
choice of slow graph is used. -/
theorem slowFrame_slope_tendsto {s α : ℝ} (F : ℕ → NewtonSlowOperatorFrame s α)
    (G : NewtonSlowOperatorFrame s α) (hL : ∀ i, (F i).L = G.L)
    (hl : Tendsto (fun i => (F i).N.lam.val) atTop (𝓝 G.N.lam.val))
    (hb : Tendsto (fun i => (F i).N.b.val) atTop (𝓝 G.N.b.val))
    (hc : Tendsto (fun i => (F i).N.c.val) atTop (𝓝 G.N.c.val))
    (ha : Tendsto (fun i => (F i).N.a.val) atTop (𝓝 G.N.a.val)) :
    Tendsto (fun i => (F i).P.val) atTop (𝓝 G.P.val) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₂ := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp hl (ε/2) hε₂,Metric.tendsto_nhds.mp hb (ε/2) hε₂,
    Metric.tendsto_nhds.mp hc (ε/2) hε₂,Metric.tendsto_nhds.mp ha (ε/2) hε₂] with i hl hb hc ha
  rw [dist_eq_norm] at hl hb hc ha ⊢
  let D := max ‖(F i).N.lam.val-G.N.lam.val‖
    (max ‖(F i).N.b.val-G.N.b.val‖ (max ‖(F i).N.c.val-G.N.c.val‖ ‖(F i).N.a.val-G.N.a.val‖))
  have hd₀ : 0 ≤ D := (norm_nonneg _).trans (le_max_left _ _)
  have hd : D < ε/2 := max_lt hl (max_lt hb (max_lt hc ha))
  have hn : NearStripNormal s (F i).N.stripValues G.L := hL i ▸ (F i).near
  have hh := slow_graph_block_stability G.large hn G.near hd₀
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (F i).small G.small (F i).graph G.graph
  exact hh.trans_lt (by linarith)

theorem sampleScaleDefect_tendsto {s α : ℝ} (F : ℕ → NewtonSlowOperatorFrame s α)
    (G : NewtonSlowOperatorFrame s α) (u : ℕ → NewtonAnalytic s) (v : NewtonAnalytic s)
    (hn : Tendsto (fun i => (F i).nSlow.val) atTop (𝓝 G.nSlow.val))
    (hu : Tendsto (fun i => (u i).val) atTop (𝓝 v.val)) :
    Tendsto (fun i => (newtonSampleScaleDefect (F i) (u i)).val) atTop
      (𝓝 (newtonSampleScaleDefect G v).val) := by
  have hlog : Tendsto (fun i => stripSlowLog (F i).nSlow.val (F i).slowNear) atTop
      (𝓝 (stripSlowLog G.nSlow.val G.slowNear)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hn (ε/2) (half_pos hε)] with i hi
    rw [dist_eq_norm] at hi ⊢
    exact (strip_log_diff_le (F i).slowNear G.slowNear).trans_lt (by linarith)
  have hShift : Tendsto (fun i => stripShift α (u i).val) atTop (𝓝 (stripShift α v.val)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with i hi
    rw [dist_eq_norm] at hi ⊢
    change ‖stripShift α ((u i).val-v.val)‖ < ε
    exact (stripShift_norm_le α _).trans_lt hi
  exact (hlog.add hu).sub hShift

set_option synthInstance.maxHeartbeats 150000 in
/-- If the sampled normal entries and scale converge while the
logarithmic defects tend to zero, the limiting actual graph has
zero logarithmic defect. -/
theorem sampleScaleDefect_limit_zero {s α : ℝ} (F : ℕ → NewtonSlowOperatorFrame s α)
    (G : NewtonSlowOperatorFrame s α) (u : ℕ → NewtonAnalytic s) (v : NewtonAnalytic s)
    (hL : ∀ i, (F i).L = G.L)
    (hl : Tendsto (fun i => (F i).N.lam.val) atTop (𝓝 G.N.lam.val))
    (hb : Tendsto (fun i => (F i).N.b.val) atTop (𝓝 G.N.b.val))
    (hc : Tendsto (fun i => (F i).N.c.val) atTop (𝓝 G.N.c.val))
    (ha : Tendsto (fun i => (F i).N.a.val) atTop (𝓝 G.N.a.val))
    (hu : Tendsto (fun i => (u i).val) atTop (𝓝 v.val))
    (hDef : Tendsto (fun i => (newtonSampleScaleDefect (F i) (u i)).val) atTop (𝓝 0)) :
    newtonSampleScaleDefect G v = 0 := by
  have hp := slowFrame_slope_tendsto F G hL hl hb hc ha
  have hn : Tendsto (fun i => (F i).nSlow.val) atTop (𝓝 G.nSlow.val) := ha.add (hc.mul hp)
  have he : (newtonSampleScaleDefect G v).val = (0 : StripFunction s) :=
    tendsto_nhds_unique (sampleScaleDefect_tendsto F G u v hn hu) hDef
  exact Subtype.ext he

#print axioms near_one_log_lipschitz
#print axioms slowFrame_slope_tendsto
#print axioms sampleScaleDefect_limit_zero

end
end CoupledNewtonData
end BasinCrisis
