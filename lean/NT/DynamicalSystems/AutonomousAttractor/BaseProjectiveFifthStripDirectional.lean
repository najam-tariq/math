import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthSuffixBudget
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveStripDirectionalFromSuffix

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
noncomputable section

/-- Both fifth graphs lie in the common real angle chart at every
actual fourth phase. -/
theorem fifthStrip_curves_near_zero (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q k L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hk : q < k)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FifthOverlapOrbitControl b p M m n q k L H Q P →
    (u:UnitAddCircle)∈fourthHigherCritical b p M m n q →
    dist (firstForwardStripCurve α a id (fun _ => τ) x k u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y k u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  let x' := forwardSplitFiber p q k (u:UnitAddCircle) x
  let y' := backwardSplitFiber p q k (u:UnitAddCircle) y
  have hx' : x'∈firstContracting b := (hc.leg false _ (forwardPhaseSeed_mem b p _ k hu hx)).splitGood
  have hy' : y'∈firstExpanding b := (hc.leg true _ (backwardPhaseSeed_mem b p _ k hu hy)).splitGood
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < q) hk.le u x y
  rw [hF,hB]
  exact fourthStrip_curves_near_zero b α τ u hb hτ hM hm hn hq hx' hy' hc.earlier
    (fourthHigherCritical_subset_third b p M m n q hu)

/-- The actual fifth strip difference has the same joint slope
error bound as the fourth. The derivative estimate itself depends
only on the terminal band and suffix budget, not on the level. -/
theorem fifthStrip_difference_directional (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m n q k L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hk : q < k)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1)
    (hwin : τ t∈initialTwistWindow)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ t)
    FifthOverlapOrbitControl b p M m n q k L H Q P →
    (r t:UnitAddCircle)∈fourthHigherCritical b p M m n q →
    ∃ v, HasDerivAt (firstStripGraphDifference α a r τ x y k) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 19*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  intro hc hθ
  have hxz := forwardPhaseSeed_mem b p _ k hθ hx
  have hyz := backwardPhaseSeed_mem b p _ k hθ hy
  obtain ⟨vF,hF,hFb⟩ := forward_directional_of_suffix b α hb hb₀ hr hτ
    (by omega : 0 < k) x (fifthSeed_terminal_suffix_budget b p hL hH hQ hP hc false _ hxz)
    (hc.leg false _ hxz).terminalGood
  obtain ⟨vB,hB,hBb⟩ := backward_directional_of_suffix b α hb hb₀ hr hτ
    (by omega : 0 < k) y (fifthSeed_terminal_suffix_budget b p hL hH hQ hP hc true _ hyz)
    (hc.leg true _ hyz).terminalGood
  obtain ⟨hFs,hBs⟩ := fifthStrip_curves_near_zero b α (τ t) (r t) hb hwin hM hm hn hq hk hx hy hc hθ
  exact ⟨vF-vB,(hF.smallAngleLift hFs).sub (hB.smallAngleLift hBs),by
    rw [show vF-vB-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)=
      (vF-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ))-vB by ring]
    exact ((abs_sub _ _).trans (add_le_add hFb hBb)).trans_eq (by ring)⟩

#print axioms fifthStrip_curves_near_zero
#print axioms fifthStrip_difference_directional

end
end AutonomousStrange.BaseProjective
