import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthBaseWidth

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

/-- The actual forward precursor is outside the expanding arc.
If an excursion is still pending one step before the clear split,
its recovery time must be exactly the split. Its earlier clear
fiber and collision obstruction certify the precursor. -/
theorem fourthForwardSplit_precursor_not_expanding (b : ℝ) (p : Parameter) (hb : 1 < b)
    {M m n q L H Q : ℕ} (hn : 0 < n) (hq : n < q)
    (hc : FourthOverlapOrbitControl b p M m n q L H Q)
    (z : Torus) (hz : z∈criticalForwardSeed b p (thirdHigherCritical b p M m n) q) :
    (((baseReturn p)^[q-n-1]) z).2∉firstExpanding b := by
  classical
  let F := baseReturn p
  let t := q-1
  let k := q-n-1
  let S := fourthLegSize M m n
  let R := excursionRecovery S (itineraryOffset false)
  let mark := fourthLegMark b p M m z false
  let good := forwardGood b p z
  have hkt : k+1 ≤ t := by dsimp only [k,t]; omega
  have hs : q-n=k+1 := by dsimp only [k]; omega
  have hleg := hc.leg false z hz
  have hgood (j : ℕ) (hj : j ≤ t) (hc' : ClearAt mark R j) : good j := hleg.2.2.1 j hj hc'
  have hsplit : ClearAt mark R (k+1) := hs ▸ hleg.2.2.2.2.2.1
  by_cases hk : ClearAt mark R k
  · exact firstContracting_subset_not_expanding hb (hgood k (by omega) hk)
  · unfold ClearAt at hk
    push Not at hk
    obtain ⟨a,j,hjk,hjm,hjR⟩ := hk
    have hend : j+R a=k+1 := by
      have hh := hsplit a j (by omega) hjm
      omega
    have hclear : ClearAt mark R (j+R a) := hend.symm ▸ hsplit
    have ht : j+R a ≤ t := hend.symm ▸ hkt
    obtain ⟨hlead,hbefore,hobs⟩ := hleg.2.2.2.2.2.2 a j hjm ht hclear
    let d := S a
    let c := j-(d-1)
    change d-1 ≤ j at hlead
    change ((F^[c]) z).2∈firstContracting b at hbefore
    have hj : j=(d-1)+c := by dsimp only [c]; omega
    have hj' : j+(d+1)=k := by
      change j+(d+1+1)=k+1 at hend
      omega
    intro hE
    apply hobs
    constructor
    · change ((F.symm^[d-1]) ((F^[j]) z)).2∈firstContracting b
      rw [hj,iterate_add_apply]
      have he : (F.symm^[d-1]) ((F^[d-1]) ((F^[c]) z))=(F^[c]) z := F.left_inv.iterate (d-1) _
      exact he.symm ▸ hbefore
    · change ((F^[d+1]) ((F^[j]) z)).2∈firstExpanding b
      rw [← iterate_add_apply,add_comm (d+1) j,hj']
      exact hE

/-- At every point of a closed third lift, the last ordinary forward
step puts the fourth split fiber strictly inside the contracting arc. -/
theorem fourthForwardSplit_mem_interior_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q L H Q : ℕ} (hn : 0 < n) (hq : n < q) (i : InitialArcLabel) {u : ℝ}
    {x : UnitAddCircle} (hx : x∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q → u∈closure (thirdHigherArcLift b p M m n i) →
    forwardSplitFiber p n q (u:UnitAddCircle) x∈interior (firstContracting b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let k := q-n-1
  let t := q-1
  let S := thirdHigherArcLift b p M m n i
  let J := secondHigherCritical b p M m
  let Z (s : ℝ) := forwardPhaseSeed p q (s:UnitAddCircle) x
  intro hc hu
  have hCJ : u∈((↑) : ℝ→UnitAddCircle) ⁻¹' closure J := by
    apply closure_minimal _ (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) hu
    intro v hv
    exact subset_closure (thirdHigherCritical_subset_second b p M m n hv.2)
  have htJ : markedPhase p (Z u) false t∈closure J := by
    change phaseOrbit p (backPhaseOrbit p (u:UnitAddCircle) (q-1)) (q-1)∈closure J
    simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hCJ
  have hMix : mixedSeedGap (closure J) (firstCritical b τ)
      (α:UnitAddCircle) M n ((1/(2*b))/2) :=
    mixedSeedGap.closure_left (by positivity : 0 < 1/(2*b)) hc.separations.thirdInitialMixed
  have hOrd : phaseOrbit p (Z u).1 k∉firstCritical b τ := by
    intro h
    have hp := (markedPhase_mixed_protection p (Z u) false M n _
      (by positivity) hMix htJ h).1
    apply hp <;> dsimp only [k,t] <;> omega
  let G (s : ℝ) := ((F^[k]) (Z s)).2
  have hg : Continuous G :=
    continuous_snd.comp ((F.continuous.iterate _).comp
      (((AddCircle.continuous_mk' (1:ℝ)).sub continuous_const).prodMk continuous_const))
  have hSub : S ⊆ {v : ℝ | (b⁻¹)^6≤verticalWeight (G v)} := by
    intro v hv
    have hseed : Z v∈criticalForwardSeed b p (thirdHigherCritical b p M m n) q :=
      forwardPhaseSeed_mem b p _ q hv.2 hx
    have hnot := fourthForwardSplit_precursor_not_expanding b p (by linarith) hn hq hc _ hseed
    change ¬ verticalWeight (G v) ≤ (b⁻¹)^6 at hnot
    exact le_of_lt (lt_of_not_ge hnot)
  have hpre : (b⁻¹)^6 ≤ verticalWeight (G u) := closure_minimal hSub
    (isClosed_le continuous_const (verticalWeight_continuous.comp hg)) hu
  have hpost := firstScale_trapping_interior_of_weight b hb₀ (by linarith) α τ
    (phaseOrbit p (Z u).1 k) (G u) hOrd hpre
  change ((F^[q-n]) (Z u)).2∈interior (firstContracting b)
  rw [show q-n=k+1 by dsimp only [k]; omega]
  have hstep := baseReturn_succ_fiber p (Z u).1 (Z u).2 k
  rw [Prod.mk.eta] at hstep
  rw [hstep]
  exact hpost

#print axioms fourthForwardSplit_precursor_not_expanding
#print axioms fourthForwardSplit_mem_interior_on_parentClosure

end
end AutonomousStrange.BaseProjective
