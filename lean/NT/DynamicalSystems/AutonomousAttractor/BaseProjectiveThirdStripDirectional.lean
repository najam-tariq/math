import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdOverlapGeometry
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveVelocityMultipliers
import NT.DynamicalSystems.AutonomousAttractor.TerminalSuffixExcursions

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
noncomputable section

/-- Every final segment of the actual third seed leg has its own
one-tenth budget. The terminal marks, including the closed upper
region, give the missing endpoint gaps. -/
theorem thirdSeed_terminal_suffix_budget (b : ℝ) (p : Parameter) (hb : 0 < b)
    {M m n L H : ℕ} (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    (hc : ThirdOverlapOrbitControl b p M m n L H)
    (inverse : Bool) (z : Torus)
    (hz : z∈(if inverse then criticalBackwardSeed b p (secondHigherCritical b p M m) n
                        else criticalForwardSeed b p (secondHigherCritical b p M m) n)) :
    let t := thirdLegEnd n inverse
    ∀ k ≤ t, 10*badSteps k (fun j => itineraryGood b p z inverse (t-k+j)) ≤ k := by
  dsimp only
  let t := thirdLegEnd n inverse
  let mark := thirdLegMark b p M z inverse
  let R := twoLevelRecovery M m (itineraryOffset inverse)
  let D := twoLevelGap (L+1) (H+1)
  have hmR (a : Bool) : 0 < R a := by
    cases a <;> cases inverse <;>
      simp [R,twoLevelRecovery,twoLevelSize,itineraryOffset]
  have hmD (a : Bool) : 80*R a ≤ D a := by
    cases a <;> cases inverse <;>
      simp only [R,D,twoLevelRecovery,twoLevelSize,itineraryOffset,twoLevelGap,
        if_true,if_false,Bool.false_eq_true,Nat.add_zero] <;> omega
  have hNR₁ := noShortReturn_closure_of_separation (firstHigherCritical b p M) (p.1:UnitAddCircle)
    (10*firstHigherWidth b M) (by have hw := firstHigherWidth_pos b hb M; positivity) H hc.firstSelf
  have hs (a : Bool) (i j : ℕ) (hij : i < j) (_ : j < t) (hi : mark a i) (hj : mark a j) :
      i+D a ≤ j := by
    cases a
    · exact markedPhase_spaced p z inverse _ L hc.earlier.initialLong hij hi.1 hj.1
    · exact markedPhase_spaced p z inverse _ H hNR₁ hij hi hj
  have sch := hc.schedule inverse z hz
  intro k hk
  exact terminal_suffix_two_level mark R D (itineraryGood b p z inverse) t k hk
    hmR hmD hs sch.2 sch.1

/-- The bounded previous forward derivative is multiplied by the
last contracting step, leaving only the last kick at leading order. -/
theorem thirdForward_directional_angular (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m n L H : ℕ} (hn : 0 < n) (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    {x : UnitAddCircle} (hx : x∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
    ThirdOverlapOrbitControl b p M m n L H →
    (r t:UnitAddCircle)∈secondHigherCritical b p M m →
    ∃ v, HasCircleDerivAt (firstForwardStripCurve α (scaleAnisotropy b hb₀) r τ x n) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 3*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let N := n-1
  let R (s : ℝ) := r s-((n-1:ℕ):ℝ)*α
  let z := forwardPhaseSeed p n (r t:UnitAddCircle) x
  let v := forwardVelocity α a R τ x t dr dτ
  let K := stripKickBound dr dτ
  let good := forwardGood b p z
  intro hc hθ
  have h₄ : 4 ≤ b := by linarith
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hz := forwardPhaseSeed_mem b p _ n hθ hx
  have hF (i : ℕ) : forwardCurveFiber α a R τ x i t=(((baseReturn p)^[i]) z).2 := by
    change (((baseReturn p)^[i]) ((R t:UnitAddCircle),x)).2=_
    rw [show (R t:UnitAddCircle)=backPhaseOrbit p (r t:UnitAddCircle) (n-1) from
      forwardSeed_coe α a r τ n t]
    rfl
  have hbudget : ∀ k ≤ N, 10*badSteps k (fun i => good (N-k+i)) ≤ k :=
    thirdSeed_terminal_suffix_budget b p hb₀ hL hH hc false z hz
  have hbound : |v N| ≤ 3*K := terminal_suffix_forced_velocity b K h₄ hK good
    (fun i => |v i|) N false (by simp only [v,forwardVelocity,abs_zero]) hbudget (fun i _ =>
      forwardVelocity_multiplier_step b α hb₀ h₄ R τ x t dr dτ good i (fun h => (hF i).symm ▸ h))
  have hpost : forwardCurveFiber α a R τ x N t∈firstContracting b := by
    rw [hF]
    exact (hc.forward z hz).2.1
  let q := angleRepresentative (forwardCurveFiber α a R τ x N t)
  have hq : stretchJacobian a q ≤ (b⁻¹)^2 :=
    firstStrip_stretchJacobian_contracting b hb₀ q ((angleRepresentative_coe _).symm ▸ hpost)
  have hp : R t+(N:ℝ)*α=r t := by dsimp [R,N]; ring
  let f := BaseSine.slope (r t:UnitAddCircle)*dr+dτ
  have hlast : v n=stretchJacobian a q*v N+f := by
    have hn' : N+1=n := by dsimp [N]; omega
    calc
      _ = v (N+1) := congrArg v hn'.symm
      _ = _ := by
        change stretchJacobian a q*v N+
          (BaseSine.slope ((R t+(N:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ)=_
        rw [hp]
  refine ⟨v n,forwardVelocity_is_derivative α a x (hr.sub_const _) hτ n,?_⟩
  change |v n-f| ≤ _
  rw [hlast,add_sub_cancel_right,abs_mul,abs_of_nonneg (stretchJacobian_pos a q).le]
  exact (mul_le_mul hq hbound (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The final inverse step uses a recovered fiber in the expanding
band. Its whole derivative, including the kick, is small. -/
theorem thirdBackward_directional_angular (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m n L H : ℕ} (hn : 0 < n) (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    {x : UnitAddCircle} (hx : x∈firstExpanding b) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
    ThirdOverlapOrbitControl b p M m n L H →
    (r t:UnitAddCircle)∈secondHigherCritical b p M m →
    ∃ v, HasCircleDerivAt (firstBackwardStripCurve α (scaleAnisotropy b hb₀) r τ x n) v t ∧
      |v| ≤ 16*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let N := n-1
  let R (s : ℝ) := r s+((n+1:ℕ):ℝ)*α
  let z := backwardPhaseSeed p n (r t:UnitAddCircle) x
  let v := backwardVelocity α a R τ x t dr dτ
  let K := stripKickBound dr dτ
  let good (i : ℕ) := backwardGood b p z (i+1)
  intro hc hθ
  have h₄ : 4 ≤ b := by linarith
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hz := backwardPhaseSeed_mem b p _ n hθ hx
  have hB (i : ℕ) : backwardCurveFiber α a R τ x i t=(((baseReturn p).symm^[i]) z).2 := by
    change (((baseReturn p).symm^[i]) ((R t:UnitAddCircle),x)).2=_
    rw [show (R t:UnitAddCircle)=phaseOrbit p (r t:UnitAddCircle) (n+1) from
      backwardSeed_coe α a r τ n t]
    rfl
  have hbudget (k : ℕ) (hk : k ≤ N) : 10*badSteps k (fun i => good (N-k+i)) ≤ k := by
    have h := thirdSeed_terminal_suffix_budget b p hb₀ hL hH hc true z hz k
      (show k≤n by dsimp [N] at hk; omega)
    change (10*badSteps k (fun i => backwardGood b p z (n-k+i))) ≤ k at h
    change (10*badSteps k (fun i => backwardGood b p z (N-k+i+1))) ≤ k
    have he (i : ℕ) : N-k+i+1=n-k+i := by dsimp [N] at hk ⊢; omega
    simpa only [he] using h
  have hbound : |v N| ≤ 3*K := terminal_suffix_forced_velocity b K h₄ hK good
    (fun i => |v i|) N true (by simp only [v,backwardVelocity,abs_zero]) hbudget (fun i _ =>
      backwardVelocity_multiplier_step b α hb₀ h₄ R τ x t dr dτ good i (fun h => (hB (i+1)).symm ▸ h))
  have hn' : N+1=n := by dsimp [N]; omega
  have hpost : backwardCurveFiber α a R τ x (N+1) t∈firstExpanding b := by
    rw [hB,hn']
    exact (hc.backward z hz).2.1
  have hlast := ((backwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ N).2 hpost).1
  change |v (N+1)| ≤ (2/b)^2*(|v N|+K) at hlast
  rw [hn'] at hlast
  refine ⟨v n,backwardVelocity_is_derivative α a x (hr.add_const _) hτ n,?_⟩
  exact hlast.trans ((mul_le_mul_of_nonneg_left (add_le_add hbound (le_refl K)) (by positivity)).trans_eq
    (by ring))

/-- The actual third strip fibers lie in the small real chart at every
interior parent phase. The split factorization first reaches the
second strips, then the initial strips. -/
theorem thirdStrip_curves_near_zero (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    ThirdOverlapOrbitControl b p M m n L H →
    (u:UnitAddCircle)∈secondHigherCritical b p M m →
    dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y n u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hθ
  have hθ' := secondHigherCritical_subset_first b p M m hθ
  have hθ'' := firstHigherCritical_subset_initial b p M hθ'
  let x' := forwardSplitFiber p m n (u:UnitAddCircle) x
  let y' := backwardSplitFiber p m n (u:UnitAddCircle) y
  have hx' : x'∈firstContracting b := (hc.forward _ (forwardPhaseSeed_mem b p _ n hθ hx)).1
  have hy' : y'∈firstExpanding b := (hc.backward _ (backwardPhaseSeed_mem b p _ n hθ hy)).1
  have hx'' : forwardSplitFiber p M m (u:UnitAddCircle) x'∈firstContracting b :=
    (hc.earlier.forward _ (forwardPhaseSeed_mem b p _ m hθ' hx')).1 (m-M) ⟨le_rfl,by omega⟩
  have hy'' : backwardSplitFiber p M m (u:UnitAddCircle) y'∈firstExpanding b :=
    (hc.earlier.backward _ (backwardPhaseSeed_mem b p _ m hθ' hy')).1 (m-M) ⟨le_rfl,by omega⟩
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < m) hn.le u x y
  obtain ⟨hF',hB'⟩ := secondStripCurves_factor α a τ hM hm.le u x' y'
  rw [hF,hB]
  change dist (firstForwardStripCurve α a id (fun _ => τ) x' m u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y' m u) 0 < 1/4
  rw [hF',hB']
  exact ⟨firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx'' hM hτ hθ'' hc.earlier.initial,
    firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy'' M hθ'' hc.earlier.initial⟩

/-- Joint derivative in the real chart of the two actual third strips. -/
theorem thirdStrip_difference_directional (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hL : 80*(M+2) ≤ L+1)
    (hH : 80*(m+2) ≤ H+1) (hwin : τ t∈initialTwistWindow)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ t)
    ThirdOverlapOrbitControl b p M m n L H →
    (r t:UnitAddCircle)∈secondHigherCritical b p M m →
    ∃ v, HasDerivAt (firstStripGraphDifference α a r τ x y n) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 19*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  intro hc hθ
  obtain ⟨vF,hF,hFb⟩ := thirdForward_directional_angular b α hb hb₀ hr hτ
    (by omega : 0 < n) hL hH hx hc hθ
  obtain ⟨vB,hB,hBb⟩ := thirdBackward_directional_angular b α hb hb₀ hr hτ
    (by omega : 0 < n) hL hH hy hc hθ
  obtain ⟨hFs,hBs⟩ := thirdStrip_curves_near_zero b α (τ t) (r t) hb hwin hM hm hn hx hy hc hθ
  exact ⟨vF-vB,(hF.smallAngleLift hFs).sub (hB.smallAngleLift hBs),by
    rw [show vF-vB-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)=
      (vF-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ))-vB by ring]
    exact ((abs_sub _ _).trans (add_le_add hFb hBb)).trans_eq (by ring)⟩

#print axioms thirdSeed_terminal_suffix_budget
#print axioms thirdForward_directional_angular
#print axioms thirdBackward_directional_angular
#print axioms thirdStrip_difference_directional

end
end AutonomousStrange.BaseProjective
