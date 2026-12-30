import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthSuffixBudget
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveStripDirectionalFromSuffix

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
noncomputable section

/-- Both fourth graphs lie in the common real angle chart at every
actual third phase. -/
theorem fourthStrip_curves_near_zero (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    (u:UnitAddCircle)∈thirdHigherCritical b p M m n →
    dist (firstForwardStripCurve α a id (fun _ => τ) x q u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y q u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  let x' := forwardSplitFiber p n q (u:UnitAddCircle) x
  let y' := backwardSplitFiber p n q (u:UnitAddCircle) y
  have hx' : x'∈firstContracting b := (hc.leg false _ (forwardPhaseSeed_mem b p _ q hu hx)).1
  have hy' : y'∈firstExpanding b := (hc.leg true _ (backwardPhaseSeed_mem b p _ q hu hy)).1
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < n) hq.le u x y
  rw [hF,hB]
  exact thirdStrip_curves_near_zero b α τ u hb hτ hM hm hn hx' hy' hc.earlier
    (thirdHigherCritical_subset_second b p M m n hu)

/-- The actual fourth strip difference has the same joint slope
error bound as the third. The derivative estimate itself depends
only on the terminal band and suffix budget, not on the level. -/
theorem fourthStrip_difference_directional (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    (hwin : τ t∈initialTwistWindow)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ t)
    FourthOverlapOrbitControl b p M m n q L H Q →
    (r t:UnitAddCircle)∈thirdHigherCritical b p M m n →
    ∃ v, HasDerivAt (firstStripGraphDifference α a r τ x y q) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 19*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  intro hc hθ
  have hxz := forwardPhaseSeed_mem b p _ q hθ hx
  have hyz := backwardPhaseSeed_mem b p _ q hθ hy
  obtain ⟨vF,hF,hFb⟩ := forward_directional_of_suffix b α hb hb₀ hr hτ
    (by omega : 0 < q) x (fourthSeed_terminal_suffix_budget b p hb₀ hL hH hQ hc false _ hxz)
    (hc.leg false _ hxz).2.1
  obtain ⟨vB,hB,hBb⟩ := backward_directional_of_suffix b α hb hb₀ hr hτ
    (by omega : 0 < q) y (fourthSeed_terminal_suffix_budget b p hb₀ hL hH hQ hc true _ hyz)
    (hc.leg true _ hyz).2.1
  obtain ⟨hFs,hBs⟩ := fourthStrip_curves_near_zero b α (τ t) (r t) hb hwin hM hm hn hq hx hy hc hθ
  exact ⟨vF-vB,(hF.smallAngleLift hFs).sub (hB.smallAngleLift hBs),by
    rw [show vF-vB-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)=
      (vF-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ))-vB by ring]
    exact ((abs_sub _ _).trans (add_le_add hFb hBb)).trans_eq (by ring)⟩

#print axioms fourthStrip_curves_near_zero
#print axioms fourthStrip_difference_directional

end
end AutonomousStrange.BaseProjective
