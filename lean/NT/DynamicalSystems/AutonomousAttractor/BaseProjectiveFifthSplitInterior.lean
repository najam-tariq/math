import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthBaseWidth

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

/-- The ordinary step at the split gives strict trapping on the
closed parent lift from the open-lift precursor condition. The
proof uses only continuity and the weak trapping threshold. -/
theorem forwardSplitFiber_interior_of_precursor (b α τ : ℝ) (hb : 24 ≤ b)
    {split next : ℕ} (hn : split < next) (S : Set ℝ) (x : UnitAddCircle) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let Z (u : ℝ) := forwardPhaseSeed p next (u:UnitAddCircle) x
    let k := next-split-1
    (∀ u∈S, (((baseReturn p)^[k]) (Z u)).2∉firstExpanding b) →
    (∀ u∈closure S, phaseOrbit p (Z u).1 k∉firstCritical b τ) →
    ∀ u∈closure S, forwardSplitFiber p split next (u:UnitAddCircle) x∈interior (firstContracting b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let Z (u : ℝ) := forwardPhaseSeed p next (u:UnitAddCircle) x
  let F := baseReturn p
  let k := next-split-1
  let G (u : ℝ) := ((F^[k]) (Z u)).2
  intro hpre hord u hu
  have hg : Continuous G :=
    continuous_snd.comp ((F.continuous.iterate _).comp
      (((AddCircle.continuous_mk' (1:ℝ)).sub continuous_const).prodMk continuous_const))
  have hSub : S⊆{v : ℝ | (b⁻¹)^6≤verticalWeight (G v)} := by
    intro v hv
    have h := hpre v hv
    change ¬ verticalWeight (G v) ≤ (b⁻¹)^6 at h
    exact le_of_lt (lt_of_not_ge h)
  have hcl : (b⁻¹)^6 ≤ verticalWeight (G u) := closure_minimal hSub
    (isClosed_le continuous_const (verticalWeight_continuous.comp hg)) hu
  have hpost := firstScale_trapping_interior_of_weight b hb₀ (by linarith) α τ
    (phaseOrbit p (Z u).1 k) (G u) (hord u hu) hcl
  change ((F^[next-split]) (Z u)).2∈interior (firstContracting b)
  rw [show next-split=k+1 by dsimp only [k]; omega]
  have hstep := baseReturn_succ_fiber p (Z u).1 (Z u).2 k
  rw [Prod.mk.eta] at hstep
  rw [hstep]
  exact hpost

/-- The fifth forward split belongs to the interior throughout the
closed fourth lift. The ordinary phase follows from the previous
mixed gap against the initial region. -/
theorem fifthForwardSplit_mem_interior_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q r L H Q P : ℕ} (hq : 0 < q) (hr : q < r)
    (i : InitialArcLabel) {u : ℝ} {x : UnitAddCircle} (hx : x∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P → u∈closure (fourthHigherArcLift b p M m n q i) →
    forwardSplitFiber p q r (u:UnitAddCircle) x∈interior (firstContracting b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := fourthHigherArcLift b p M m n q i
  let Z (v : ℝ) := forwardPhaseSeed p r (v:UnitAddCircle) x
  let k := r-q-1
  let t := r-1
  intro hc hu
  refine forwardSplitFiber_interior_of_precursor b α τ hb hr S x ?_ ?_ u hu
  · intro v hv
    have hz := forwardPhaseSeed_mem b p _ r hv.2 hx
    exact (hc.leg false _ hz).forward_precursor_not_expanding (by linarith) hq hr
  · intro v hv
    have hV : v∈((↑) : ℝ→UnitAddCircle) ⁻¹' closure (thirdHigherCritical b p M m n) := by
      apply closure_minimal _ (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) hv
      intro w hw
      exact subset_closure (fourthHigherCritical_subset_third b p M m n q hw.2)
    have htV : markedPhase p (Z v) false t∈closure (thirdHigherCritical b p M m n) := by
      change phaseOrbit p (backPhaseOrbit p (v:UnitAddCircle) (r-1)) (r-1)∈_
      simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hV
    have hmix := mixedSeedGap.closure_left (by positivity : 0 < 1/(2*b)) hc.earlier.fourthMixed.initial
    change phaseOrbit p (Z v).1 k∉firstCritical b τ
    intro hI
    have hp := (markedPhase_mixed_protection p (Z v) false M q _ (by positivity) hmix htV hI).1
    apply hp <;> dsimp only [k,t] <;> omega

#print axioms forwardSplitFiber_interior_of_precursor
#print axioms fifthForwardSplit_mem_interior_on_parentClosure

end
end AutonomousStrange.BaseProjective
