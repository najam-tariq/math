import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveExcursionVelocities
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripFactorization

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- At the end of the long forward leg only the last sine kick
has a derivative of order one. The earlier derivative is uniformly
bounded after every sufficiently old excursion. -/
theorem secondForward_directional_angular (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m L : ℕ} (hM : 0 < M) (hm : M < m) (hL : 7*(M+2) ≤ L)
    {x : UnitAddCircle} (hx : x∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
    SecondOverlapOrbitControl b p M m L →
    (r t:UnitAddCircle)∈firstHigherCritical b p M →
    ∃ v, HasCircleDerivAt (firstForwardStripCurve α (scaleAnisotropy b hb₀) r τ x m) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 3*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let n := m-1
  let R (s : ℝ) := r s-((m-1:ℕ):ℝ)*α
  let z := forwardPhaseSeed p m (r t:UnitAddCircle) x
  let v := forwardVelocity α a R τ x t dr dτ
  let K := stripKickBound dr dτ
  let e (i : ℕ) := |v i|
  let mark := forwardMark b p z
  intro hc hθ
  have h₄ : 4 ≤ b := by linarith
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hz := forwardPhaseSeed_mem b p _ m hθ hx
  have hF (i : ℕ) : forwardCurveFiber α a R τ x i t=(((baseReturn p)^[i]) z).2 := by
    change (((baseReturn p)^[i]) ((R t:UnitAddCircle),x)).2=_
    rw [show (R t:UnitAddCircle)=backPhaseOrbit p (r t:UnitAddCircle) (m-1) from
      forwardSeed_coe α a r τ m t]
    rfl
  have hold : mark n := firstHigherCritical_subset_initial b p M hz.1
  have hSep (i j : ℕ) (hij : i < j) (hj : j < n) (hi : mark i) (hj' : mark j) :
      i+7*(M+2) ≤ j :=
    (Nat.add_le_add_left (by omega : 7*(M+2) ≤ L+1) i).trans
      (forwardMark_spaced b p z hc.initialLong hij hi hj')
  have hglob (i : ℕ) (_ : i < n) : e (i+1)+K ≤ b^5*(e i+K) :=
    (forwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ i).1
  have hclean (i : ℕ) (hi : i < n) (hold : ∀ j ≤ i, mark j → j+(M+2) ≤ i) :
      e (i+1) ≤ b⁻¹*e i+K := by
    have hgood := hc.forward_recovered z hz i hi.le (fun j hj => hold j hj.le)
    apply (forwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ i).2
    rw [hF]
    exact hgood
  have hbound : |v n| ≤ 3*K := SeparatedExcursions.forced_excursion_envelope b K h₄ hK
    (by omega : 0 < M+2) e mark (by simpa only [e,v,forwardVelocity,abs_zero] using
      (show 0 ≤ 3*K by positivity)) hSep hglob hclean n le_rfl
    (fun i hi hmark => (Nat.add_le_add_left (by omega : 7*(M+2) ≤ L+1) i).trans
      (forwardMark_spaced b p z hc.initialLong hi hmark hold))
  have hpost : forwardCurveFiber α a R τ x n t∈firstContracting b := by
    rw [hF]
    exact (hc.forward z hz).1 n ⟨by dsimp [n]; omega,le_rfl⟩
  let q := angleRepresentative (forwardCurveFiber α a R τ x n t)
  have hq : stretchJacobian a q ≤ (b⁻¹)^2 :=
    firstStrip_stretchJacobian_contracting b hb₀ q ((angleRepresentative_coe _).symm ▸ hpost)
  have hp : R t+(n:ℝ)*α=r t := by dsimp [R,n]; ring
  let f := BaseSine.slope (r t:UnitAddCircle)*dr+dτ
  have hlast : v m=stretchJacobian a q*v n+f := by
    have hn : n+1=m := by dsimp [n]; omega
    calc
      _ = v (n+1) := congrArg v hn.symm
      _ = _ := by
        change stretchJacobian a q*v n+
          (BaseSine.slope ((R t+(n:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ)=_
        rw [hp]
  refine ⟨v m,forwardVelocity_is_derivative α a x (hr.sub_const _) hτ m,?_⟩
  change |v m-f| ≤ _
  rw [hlast,add_sub_cancel_right,abs_mul,abs_of_nonneg (stretchJacobian_pos a q).le]
  exact (mul_le_mul hq hbound (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The final inverse derivative is small, since the recovered fiber
is in the expanding band of the forward map. -/
theorem secondBackward_directional_angular (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m L : ℕ} (hM : 0 < M) (hm : M < m) (hL : 7*(M+2) ≤ L)
    {x : UnitAddCircle} (hx : x∈firstExpanding b) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
    SecondOverlapOrbitControl b p M m L →
    (r t:UnitAddCircle)∈firstHigherCritical b p M →
    ∃ v, HasCircleDerivAt (firstBackwardStripCurve α (scaleAnisotropy b hb₀) r τ x m) v t ∧
      |v| ≤ 16*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let n := m-1
  let R (s : ℝ) := r s+((m+1:ℕ):ℝ)*α
  let z := backwardPhaseSeed p m (r t:UnitAddCircle) x
  let v := backwardVelocity α a R τ x t dr dτ
  let K := stripKickBound dr dτ
  let e (i : ℕ) := |v i|
  let mark := backwardMark b p z
  intro hc hθ
  have h₄ : 4 ≤ b := by linarith
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hz := backwardPhaseSeed_mem b p _ m hθ hx
  have hB (i : ℕ) : backwardCurveFiber α a R τ x i t=(((baseReturn p).symm^[i]) z).2 := by
    change (((baseReturn p).symm^[i]) ((R t:UnitAddCircle),x)).2=_
    rw [show (R t:UnitAddCircle)=phaseOrbit p (r t:UnitAddCircle) (m+1) from
      backwardSeed_coe α a r τ m t]
    rfl
  have hold : mark m := firstHigherCritical_subset_initial b p M hz.1
  have hSep (i j : ℕ) (hij : i < j) (hj : j < n) (hi : mark i) (hj' : mark j) :
      i+7*(M+2) ≤ j :=
    (Nat.add_le_add_left (by omega : 7*(M+2) ≤ L+1) i).trans
      (backwardMark_spaced b p z hc.initialLong hij hi hj')
  have hglob (i : ℕ) (_ : i < n) : e (i+1)+K ≤ b^5*(e i+K) :=
    (backwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ i).1
  have hclean (i : ℕ) (hi : i < n) (hold : ∀ j ≤ i, mark j → j+(M+2) ≤ i) :
      e (i+1) ≤ b⁻¹*e i+K := by
    have hgood := hc.backward_recovered z hz (i+1) (by dsimp [n] at hi; omega)
      (fun j hj hjm => by have h := hold j (by omega) hjm; omega)
    have hgood' : backwardCurveFiber α a R τ x (i+1) t∈firstExpanding b := by
      rw [hB]
      exact hgood
    exact ((backwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ i).2 hgood').2
  have hbound : |v n| ≤ 3*K := SeparatedExcursions.forced_excursion_envelope b K h₄ hK
    (by omega : 0 < M+2) e mark (by simpa only [e,v,backwardVelocity,abs_zero] using
      (show 0 ≤ 3*K by positivity)) hSep hglob hclean n le_rfl
    (fun i hi hmark => by
      have hi' : i < m := by dsimp only [n] at hi; omega
      have h := backwardMark_spaced b p z hc.initialLong hi' hmark hold
      dsimp [n]
      omega)
  have hn : n+1=m := by dsimp [n]; omega
  have hpost : backwardCurveFiber α a R τ x (n+1) t∈firstExpanding b := by
    rw [hB,hn]
    exact (hc.backward z hz).1 m ⟨by omega,le_rfl⟩
  have hlast := ((backwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ n).2 hpost).1
  change |v (n+1)| ≤ (2/b)^2*(|v n|+K) at hlast
  rw [hn] at hlast
  refine ⟨v m,backwardVelocity_is_derivative α a x (hr.add_const _) hτ m,?_⟩
  exact hlast.trans ((mul_le_mul_of_nonneg_left (add_le_add hbound (le_refl K)) (by positivity)).trans_eq
    (by ring))

/-- Joint directional estimate in the actual second overlap chart.
It holds for every contracting/expanding pair of seed fibers. -/
theorem secondStrip_difference_directional (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m L : ℕ} (hM : 0 < M) (hm : M < m) (hL : 7*(M+2) ≤ L)
    (hwin : τ t∈initialTwistWindow)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ t)
    SecondOverlapOrbitControl b p M m L →
    (r t:UnitAddCircle)∈firstHigherCritical b p M →
    ∃ v, HasDerivAt (firstStripGraphDifference α a r τ x y m) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 19*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  intro hc hθ
  obtain ⟨vF,hF,hFb⟩ := secondForward_directional_angular b α hb hb₀ hr hτ hM hm hL hx hc hθ
  obtain ⟨vB,hB,hBb⟩ := secondBackward_directional_angular b α hb hb₀ hr hτ hM hm hL hy hc hθ
  have hx' : forwardSplitFiber p M m (r t:UnitAddCircle) x∈firstContracting b :=
    (hc.forward _ (forwardPhaseSeed_mem b p _ m hθ hx)).1 (m-M) ⟨le_rfl,by omega⟩
  have hy' : backwardSplitFiber p M m (r t:UnitAddCircle) y∈firstExpanding b :=
    (hc.backward _ (backwardPhaseSeed_mem b p _ m hθ hy)).1 (m-M) ⟨le_rfl,by omega⟩
  have hθ' := firstHigherCritical_subset_initial b p M hθ
  have hfsmall : dist (firstForwardStripCurve α a r τ x m t) 0 < 1/4 := by
    change dist (firstForwardStripCurve α a id (fun _ => τ t) x m (r t)) 0 < 1/4
    rw [(secondStripCurves_factor α a (τ t) hM hm.le (r t) x y).1]
    exact firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ t) hx' hM hwin hθ' hc.initial
  have hbsmall : dist (firstBackwardStripCurve α a r τ y m t) 0 < 1/4 := by
    change dist (firstBackwardStripCurve α a id (fun _ => τ t) y m (r t)) 0 < 1/4
    rw [(secondStripCurves_factor α a (τ t) hM hm.le (r t) x y).2]
    exact firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ t) hy' M hθ' hc.initial
  refine ⟨vF-vB,(hF.smallAngleLift hfsmall).sub (hB.smallAngleLift hbsmall),?_⟩
  let f := BaseSine.slope (r t:UnitAddCircle)*dr+dτ
  change |vF-vB-f| ≤ _
  rw [show vF-vB-f=(vF-f)-vB by ring]
  exact ((abs_sub _ _).trans (add_le_add hFb hBb)).trans_eq (by ring)

#print axioms secondForward_directional_angular
#print axioms secondBackward_directional_angular
#print axioms secondStrip_difference_directional

end
end AutonomousStrange.BaseProjective
