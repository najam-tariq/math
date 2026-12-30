import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveStripDerivativeBounds

namespace AutonomousStrange.BaseProjective

open Set Function Filter
open scoped Topology
noncomputable section

def firstForwardStripCurve (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x : UnitAddCircle)
    (M : ℕ) (t : ℝ) : UnitAddCircle :=
  forwardCurveFiber α a (fun s => r s-((M-1:ℕ):ℝ)*α) τ x M t

def firstBackwardStripCurve (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x : UnitAddCircle)
    (M : ℕ) (t : ℝ) : UnitAddCircle :=
  backwardCurveFiber α a (fun s => r s+((M+1:ℕ):ℝ)*α) τ x M t

theorem forwardSeed_coe (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (M : ℕ) (t : ℝ) :
    ((r t-((M-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) =
      backPhaseOrbit (α,a,τ t) (r t:UnitAddCircle) (M-1) := by
  rw [backPhaseOrbit,AddCircle.coe_sub,← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem backwardSeed_coe (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (M : ℕ) (t : ℝ) :
    ((r t+((M+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) =
      phaseOrbit (α,a,τ t) (r t:UnitAddCircle) (M+1) := by
  rw [phaseOrbit,AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul]

/-- Correct forward and inverse phases for arbitrary seed points,
so the moving fibers are slices of the actual strip images. -/
theorem firstForwardStripCurve_mem (b α : ℝ) (a : Pos) (r τ : ℝ→ℝ) {x : UnitAddCircle}
    (hx : x∈firstContracting b) {M : ℕ} (hM : 0 < M) {t : ℝ}
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t)) :
    ((r t:UnitAddCircle)+(α:UnitAddCircle),firstForwardStripCurve α a r τ x M t)
      ∈ firstForwardStrip b (α,a,τ t) M := by
  refine (firstForwardStrip_slice b (α,a,τ t) hM _ _).mpr ⟨hcrit,x,hx,?_⟩
  unfold firstForwardStripCurve forwardCurveFiber
  rw [forwardSeed_coe]

theorem firstBackwardStripCurve_mem (b α : ℝ) (a : Pos) (r τ : ℝ→ℝ) {x : UnitAddCircle}
    (hx : x∈firstExpanding b) (M : ℕ) {t : ℝ}
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t)) :
    ((r t:UnitAddCircle)+(α:UnitAddCircle),firstBackwardStripCurve α a r τ x M t)
      ∈ firstBackwardStrip b (α,a,τ t) M := by
  refine (firstBackwardStrip_slice b (α,a,τ t) M _ _).mpr ⟨hcrit,x,hx,?_⟩
  unfold firstBackwardStripCurve backwardCurveFiber
  rw [backwardSeed_coe]

theorem forward_leg_avoids (b α : ℝ) (a : Pos) (r τ : ℝ→ℝ) {x : UnitAddCircle}
    (hx : x∈firstContracting b) {M : ℕ} {t : ℝ}
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    ∀ k < M-1, phaseOrbit (α,a,τ t) ((r t-((M-1:ℕ):ℝ)*α:ℝ):UnitAddCircle) k∉firstCritical b (τ t) := by
  let p : Parameter := (α,a,τ t)
  let z : Torus := (backPhaseOrbit p (r t:UnitAddCircle) (M-1),x)
  have hz : z∈firstForwardSeed b p M := by
    refine ⟨?_,hx⟩
    change phaseOrbit p (backPhaseOrbit p (r t:UnitAddCircle) (M-1)) (M-1)∈firstCritical b (τ t)
    simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hcrit
  intro k hk
  rw [forwardSeed_coe]
  exact forwardSeed_avoids_before b p hNR hz hk

theorem backward_leg_avoids (b α : ℝ) (a : Pos) (r τ : ℝ→ℝ) {x : UnitAddCircle}
    (hx : x∈firstExpanding b) {M : ℕ} {t : ℝ}
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    ∀ k < M, backPhaseOrbit (α,a,τ t) ((r t+((M+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) (k+1)∉firstCritical b (τ t) := by
  let p : Parameter := (α,a,τ t)
  let z : Torus := (phaseOrbit p (r t:UnitAddCircle) (M+1),x)
  have hz : z∈firstBackwardSeed b p M := by
    refine ⟨?_,hx⟩
    change backPhaseOrbit p (phaseOrbit p (r t:UnitAddCircle) (M+1)) (M+1)∈firstCritical b (τ t)
    simpa only [phaseOrbit,backPhaseOrbit,add_sub_cancel_right] using hcrit
  intro k hk
  rw [backwardSeed_coe]
  exact backwardSeed_avoids_inputs b p hNR hz hk

theorem firstForwardStripCurve_directional (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {x : UnitAddCircle} (hx : x∈firstContracting b) {M : ℕ} (hM : 0 < M)
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    ∃ v, HasCircleDerivAt (firstForwardStripCurve α (scaleAnisotropy b hb₀) r τ x M) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 2*(b⁻¹)^2*stripKickBound dr dτ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let r₀ (s : ℝ) := r s-(n:ℝ)*α
  have hr₀ : HasDerivAt r₀ dr t := hr.sub_const _
  have hav := forward_leg_avoids b α (scaleAnisotropy b hb₀) r τ hx hcrit hNR
  obtain ⟨v,hv,hv'⟩ := firstStrip_forwardCurve_final_derivative b hb hb₀ α hr₀ hτ x hx n
    (by simpa only [Nat.add_sub_cancel] using hav)
  refine ⟨v,?_ ,?_⟩
  · simpa only [firstForwardStripCurve,Nat.add_sub_cancel] using hv
  · convert hv' using 1
    have he : r₀ t+(n:ℝ)*α=r t := by dsimp [r₀]; ring
    rw [he]

theorem firstBackwardStripCurve_directional (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {x : UnitAddCircle} (hx : x∈firstExpanding b) (M : ℕ)
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    ∃ v, HasCircleDerivAt (firstBackwardStripCurve α (scaleAnisotropy b hb₀) r τ x M) v t ∧
      |v| ≤ 2*(2/b)^2*stripKickBound dr dτ :=
  firstStrip_backwardCurve_derivative b hb hb₀ α (hr.add_const _) hτ x hx M
    (backward_leg_avoids b α (scaleAnisotropy b hb₀) r τ hx hcrit hNR)

/-- Directional derivative of the lifted difference of the actual
post-collision strips. The error bound is independent of the return
length and holds in both the phase and twist directions. -/
theorem firstStrip_difference_angular_derivative (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {M : ℕ} (hM : 0 < M) (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    ∃ v, HasCircleDerivAt
      (fun s => firstForwardStripCurve α (scaleAnisotropy b hb₀) r τ x M s -
        firstBackwardStripCurve α (scaleAnisotropy b hb₀) r τ y M s) v t ∧
        |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 10*(b⁻¹)^2*stripKickBound dr dτ := by
  obtain ⟨a,ha,ha'⟩ := firstForwardStripCurve_directional b hb hb₀ α hr hτ hx hM hcrit hNR
  obtain ⟨c,hc,hc'⟩ := firstBackwardStripCurve_directional b hb hb₀ α hr hτ hy M hcrit hNR
  refine ⟨a-c,ha.sub hc,?_⟩
  let f := BaseSine.slope (r t:UnitAddCircle)*dr+dτ
  change |a-c-f| ≤ _
  rw [show a-c-f=(a-f)-c by ring]
  exact ((abs_sub _ _).trans (add_le_add ha' hc')).trans_eq (by ring)

#print axioms firstForwardStripCurve_mem
#print axioms firstBackwardStripCurve_mem
#print axioms firstStrip_difference_angular_derivative

end
end AutonomousStrange.BaseProjective
