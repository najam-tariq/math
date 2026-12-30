import NT.GeometryAndTopology.LagrangianEnds.EndCurves
import NT.GeometryAndTopology.LagrangianEnds.Quadratic

open Filter Topology Set Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace FGEnds

theorem axis_quadratic_limit (B : GeometricBook) :
    Tendsto (fun t : ℝ => discrepancy (endPlane B (2*t,0)) / (t:ℂ)^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (16 : ℂ)) := by
  let d (t : ℝ) := Real.exp (2*t) - Real.exp (-(2*t))
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (2*t)) 2 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (2*(0:ℝ))).comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2*t))) (-2) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-(2*(0:ℝ)))).comp 0 (((hasDerivAt_id' (0:ℝ)).const_mul 2).neg)
  have hd : HasDerivAt d 4 0 := by
    have h : (2:ℝ)-(-2) = 4 := by norm_num
    exact h ▸ h1.sub h2
  have hzero : d 0 = 0 := by simp [d]
  have hsl : slope d 0 = fun t => d t / t := by funext t; simp [slope_def_field,hzero]
  have hraw : Tendsto (fun t => d t / t) (𝓝[≠] (0:ℝ)) (𝓝 4) := hsl ▸ hd.tendsto_slope
  have hpow : Tendsto (fun t => (((d t / t : ℝ) : ℂ)^2)) (𝓝[≠] (0:ℝ)) (𝓝 (16:ℂ)) := by
    have he := ((Complex.continuous_ofReal.tendsto 4).comp hraw).pow 2
    norm_num at he
    simpa only [Complex.ofReal_div] using he
  apply hpow.congr'
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [discrepancy_axis, Complex.ofReal_div, div_pow]
    simp [d])

theorem paired_trace_limit (a b : ℝ → SL) (U W : Mat)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : HasDerivAt (fun t => (a t).val) U 0)
    (hb : HasDerivAt (fun t => (b t).val) W 0) :
    Tendsto (fun t : ℝ => (squaredSL (a t)-squaredSL (b t)) / (t:ℂ)^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-4*U.det - (-4*W.det))) := by
  apply ((trace_quadratic_limit a U ha0 ha).sub (trace_quadratic_limit b W hb0 hb)).congr'
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [← sub_div]
    ring_nf)

end FGEnds
