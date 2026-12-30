import Witness.LanfordSmoothReturnGerm
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The tangent of the exact real return is the limit of its affine
difference quotient in each spatial jet, including at interval endpoints. -/
theorem normalizedRealReturn_affine_jet_limit {G h : ℝ → ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) (hh : ContDiff ℝ shapeSmoothOrder h)
    (hGe : Function.Even G) (hhe : Function.Even h) (hG₀ : G 0=1) (hh₀ : h 0=0)
    (hs : G 1≠0) (j : ℕ) (x : ℝ) :
    Tendsto (fun t => t⁻¹*(iteratedDeriv j (normalizedRealReturn (fun y => G y+t*h y)) x-
      iteratedDeriv j (normalizedRealReturn G) x))
      (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv j (normalizedRealReturnTangent G h) x)) := by
  let A := fun z : ℝ×ℝ => G z.2+z.1*h z.2
  have hA : ContDiff ℝ shapeSmoothOrder A := (hG.comp contDiff_snd).add
    (contDiff_fst.mul (hh.comp contDiff_snd))
  have hAe : ∀ t, Function.Even (fun x => A (t,x)) := fun t x => by simp [A,hGe x,hhe x]
  have hA₀ : ∀ t, A (t,0)=1 := fun _ => by simp [A,hG₀,hh₀]
  obtain ⟨H,hH,_,_,hEq⟩ := exists_smooth_real_return_germ hA hAe hA₀ (0:ℝ)
    (by simpa [A] using hs)
  let R := fun t => normalizedRealReturn (fun y => G y+t*h y)
  have hEq' : (fun t y => H (t,y)) =ᶠ[𝓝 (0:ℝ)] R :=
    hEq.mono (fun t ht => funext ht)
  have hZero : R 0=normalizedRealReturn G := by
    dsimp only [R]
    simp only [zero_mul,add_zero]
  have hDer : (fun y => deriv (fun t => H (t,y)) 0)=normalizedRealReturnTangent G h := by
    funext y
    have he : (fun t => H (t,y)) =ᶠ[𝓝 (0:ℝ)] fun t => R t y :=
      hEq'.mono (fun t ht => congrFun ht y)
    rw [he.deriv_eq]
    exact (normalizedRealReturn_affine_hasDerivAt hs
      (hG.differentiable (by simp [shapeSmoothOrder]) _)
      (hG.differentiable (by simp [shapeSmoothOrder]) _)
      (hh.differentiable (by simp [shapeSmoothOrder]) _)
      (hh.differentiable (by simp [shapeSmoothOrder]) _)).deriv
  let Y := fun t => iteratedDeriv j (fun y => H (t,y)) x
  have hY : ContDiff ℝ shapeSmoothOrder Y := by
    dsimp only [Y]
    simp_rw [spaceSlice_iteratedDeriv_eq_planePartial hH j]
    exact (iter_planePartial_smooth hH (0,1) j).comp (contDiff_id.prodMk contDiff_const)
  have hY' : deriv Y 0=iteratedDeriv j (normalizedRealReturnTangent G h) x := by
    have he := mixed_iteratedDeriv_time_space hH 1 j 0 x
    simpa only [iteratedDeriv_one,hDer,Y] using he
  have hLim := ((hY.differentiable (by simp [shapeSmoothOrder]) 0).hasDerivAt).tendsto_slope_zero_right
  rw [hY'] at hLim
  have hY₀ : Y 0=iteratedDeriv j (normalizedRealReturn G) x := by
    dsimp only [Y]
    rw [hEq'.eq_of_nhds,hZero]
  refine hLim.congr' ?_
  filter_upwards [hEq'.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht
  rw [zero_add,smul_eq_mul,hY₀]
  dsimp only [Y]
  rw [ht]

#print axioms normalizedRealReturn_affine_jet_limit

end
end FeigenbaumTangency
