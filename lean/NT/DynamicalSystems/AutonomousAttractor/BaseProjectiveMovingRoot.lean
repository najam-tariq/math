import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthEndpointMotion

namespace AutonomousStrange.BaseProjective

open Set Filter Function
open scoped Topology
noncomputable section

/-- The graph difference is jointly smooth wherever its two actual
fiber values lie in the small angle chart. -/
theorem stripDifferencePair_contDiffAt_of_chart (α τ u : ℝ) (a : Pos) (n : ℕ)
    (x y : UnitAddCircle)
    (hF : dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4)
    (hB : dist (firstBackwardStripCurve α a id (fun _ => τ) y n u) 0 < 1/4) :
    ContDiffAt ℝ chartSmoothOrder (firstStripDifferencePair α a x y n) (τ,u) := by
  let z : ℝ×ℝ := (τ,u)
  let rF (z : ℝ×ℝ) := z.2-((n-1:ℕ):ℝ)*α
  let rB (z : ℝ×ℝ) := z.2+((n+1:ℕ):ℝ)*α
  have hrF : ContDiffAt ℝ chartSmoothOrder rF z := contDiffAt_snd.sub contDiffAt_const
  have hrB : ContDiffAt ℝ chartSmoothOrder rB z := contDiffAt_snd.add contDiffAt_const
  have hτ : ContDiffAt ℝ chartSmoothOrder (Prod.fst : ℝ×ℝ→ℝ) z := contDiffAt_fst
  exact ((smoothAngleAt_forward_iterate α a hrF hτ x n).smallAngleLift_contDiffAt hF).sub
    ((smoothAngleAt_backward_iterate α a hrB hτ y n).smallAngleLift_contDiffAt hB)

/-- A locally unique root in a moving open parent differentiates
by the implicit derivative. Only the parent endpoints need to be
known continuous in advance; the chosen root need not be. -/
theorem moving_parent_root_hasDerivAt {U : Set ℝ} {τ c v : ℝ}
    {lo hi e : ℝ→ℝ} {F : ℝ×ℝ→ℝ}
    (hU : IsOpen U) (hτ : τ∈U)
    (hlo : ContinuousAt lo τ) (hhi : ContinuousAt hi τ)
    (hroot : ∀ t∈U, e t∈Ioo (lo t) (hi t) ∧ F (t,e t)=0)
    (hunique : ∀ t∈U, ∀ u∈Ioo (lo t) (hi t), ∀ w∈Ioo (lo t) (hi t),
      F (t,u)=0 → F (t,w)=0 → u=w)
    (hF : ContDiffAt ℝ 1 F (τ,e τ))
    (hpartial : HasDerivAt (fun t => F (t,e τ)) c τ)
    (hphase : HasDerivAt (fun u => F (τ,u)) v (e τ)) (hv : v≠0) :
    HasDerivAt e (-c/v) τ := by
  obtain ⟨ψ,hψ,hD,hEq⟩ := implicitRealBranch hF hpartial hphase hv
  have hleft : ∀ᶠ t in 𝓝 τ, lo t < ψ t :=
    hlo.eventually_lt hD.continuousAt (hψ ▸ (hroot τ hτ).1.1)
  have hright : ∀ᶠ t in 𝓝 τ, ψ t < hi t :=
    hD.continuousAt.eventually_lt hhi (hψ ▸ (hroot τ hτ).1.2)
  have hsame : e =ᶠ[𝓝 τ] ψ := by
    filter_upwards [hU.mem_nhds hτ,hleft,hright,hEq] with t ht hl hh he
    exact hunique t ht _ (hroot t ht).1 _ ⟨hl,hh⟩ (hroot t ht).2 (he.trans (hroot τ hτ).2)
  exact hD.congr_of_eventuallyEq hsame

#print axioms stripDifferencePair_contDiffAt_of_chart
#print axioms moving_parent_root_hasDerivAt

end
end AutonomousStrange.BaseProjective
