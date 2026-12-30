import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdOverlapGeometry

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

/-- A third forward seed at the split's preceding time is outside
the expanding arc. A single lower mark may still be one step short
of recovery; the lower excursion obstruction handles that case. -/
theorem thirdForwardSplit_precursor_not_expanding (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (hH : 2*m+2*M+2 ≤ H) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    ∀ z∈criticalForwardSeed b p (secondHigherCritical b p M m) n,
      (((baseReturn p)^[n-m-1]) z).2∉firstExpanding b := by
  dsimp only
  classical
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let t := n-1
  let k := n-m-1
  intro hc z hz
  let mark := thirdLegMark b p M z false
  let R := twoLevelRecovery M m (itineraryOffset false)
  have hR₀ : R false=M+2 := rfl
  have hR₁ : R true=m+2 := rfl
  have hkt : k<t := by dsimp only [k,t]; omega
  have htQ : markedPhase p z false t∈secondHigherCritical b p M m := hz.1
  have htJ := subset_closure (secondHigherCritical_subset_first b p M m htQ)
  obtain ⟨hgood,hEnd⟩ := hc.schedule false z hz
  have hG (j : ℕ) (hj : j≤t) (hh : ClearAt mark R j) :
      ((F^[j]) z).2∈firstContracting b := hgood j hj hh
  have hUpper (j : ℕ) (hj : j<t) (hjm : mark true j) : j+H+1≤t := by
    have hg := hEnd true j hj hjm
    change j+(H+1)≤t at hg
    omega
  have hMix : mixedSeedGap (closure (firstHigherCritical b p M)) (firstCritical b τ)
      (α:UnitAddCircle) M m ((1/(2*b))/2) :=
    mixedSeedGap.closure_left (by positivity : 0 < 1/(2*b)) hc.secondMixed
  have hWindow (j : ℕ) (hj : markedPhase p z false j∈firstCritical b τ) :
      j+M < k ∨ k+M < j := by
    have hp := (markedPhase_mixed_protection p z false M m _ (by positivity) hMix htJ hj).1
    by_contra! hnear
    apply hp <;> dsimp only [k,t] at * <;> omega
  by_cases hclear : ClearAt mark R k
  · exact firstContracting_subset_not_expanding (by linarith) (hG k hkt.le hclear)
  · unfold ClearAt at hclear
    push Not at hclear
    obtain ⟨a,j,hjk,hjm,hjR⟩ := hclear
    have hjt : j<t := hjk.trans hkt
    have hLow : mark false j := by
      cases a
      · exact hjm
      · have h := hUpper j hjt hjm
        rw [hR₁] at hjR
        dsimp only [t,k] at h hjR
        omega
    have hBad : k<j+(M+2) := by
      cases a
      · simpa only [hR₀] using hjR
      · have h := hUpper j hjt hjm
        rw [hR₁] at hjR
        dsimp only [t,k] at h hjR
        omega
    have hjI : markedPhase p z false j∈firstCritical b τ := hLow.1
    have hjk' : j+(M+1)=k := by
      have hw := hWindow j hjI
      omega
    have hlead : M-1≤j := by
      have hp := (markedPhase_mixed_protection p z false M n _ (by positivity)
        hc.thirdInitialMixed htQ hjI).1
      by_contra! hbad
      apply hp <;> dsimp only [t] at * <;> omega
    let c := j-(M-1)
    have hclear' : ClearAt mark R c := by
      intro a l hl hlm
      have hlj : l<j := by dsimp only [c] at hl; omega
      cases a
      · have hs := markedPhase_spaced p z false (firstCritical b τ) L hc.earlier.initialLong
          hlj hlm.1 hjI
        rw [hR₀]
        dsimp only [c]
        omega
      · have hs := hUpper l (hlj.trans hjt) hlm
        rw [hR₁]
        dsimp only [c,t] at *
        dsimp only [k] at hjk'
        omega
    have hcGood := hG c (by dsimp only [c]; omega) hclear'
    let q := (F^[j]) z
    have hqθ : q.1=markedPhase p z false j := baseReturn_first_iterate p z j
    have hobs := firstCritical_excursion_obstruction b α τ hb hτ hM hc.earlier.initial q
      (hqθ.symm ▸ hjI) (hqθ.symm ▸ hLow.2)
    intro hE
    apply hobs
    constructor
    · have he : j=(M-1)+c := by dsimp only [c]; omega
      change ((F.symm^[M-1]) ((F^[j]) z)).2∈firstContracting b
      rw [he,iterate_add_apply]
      have hUndo : (F.symm^[M-1]) ((F^[M-1]) ((F^[c]) z))=(F^[c]) z :=
        F.left_inv.iterate (M-1) _
      exact hUndo.symm ▸ hcGood
    · dsimp only [q]
      rw [← iterate_add_apply,add_comm (M+1) j,hjk']
      exact hE

/-- At every point of a closed second lift, the last ordinary forward
step puts the third split fiber strictly inside the contracting arc. -/
theorem thirdForwardSplit_mem_interior_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (hH : 2*m+2*M+2 ≤ H) (i : InitialArcLabel) {u : ℝ}
    {x : UnitAddCircle} (hx : x∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H → u∈closure (secondHigherArcLift b p M m i) →
    forwardSplitFiber p m n (u:UnitAddCircle) x∈interior (firstContracting b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let k := n-m-1
  let t := n-1
  let S := secondHigherArcLift b p M m i
  let J := firstHigherCritical b p M
  let Z (s : ℝ) := forwardPhaseSeed p n (s:UnitAddCircle) x
  intro hc hu
  have hCJ : u∈((↑) : ℝ→UnitAddCircle) ⁻¹' closure J := by
    apply closure_minimal _ (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) hu
    intro v hv
    exact subset_closure (secondHigherCritical_subset_first b p M m hv.2)
  have htJ : markedPhase p (Z u) false t∈closure J := by
    change phaseOrbit p (backPhaseOrbit p (u:UnitAddCircle) (n-1)) (n-1)∈closure J
    simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hCJ
  have hMix : mixedSeedGap (closure J) (firstCritical b τ)
      (α:UnitAddCircle) M m ((1/(2*b))/2) :=
    mixedSeedGap.closure_left (by positivity : 0 < 1/(2*b)) hc.secondMixed
  have hOrd : phaseOrbit p (Z u).1 k∉firstCritical b τ := by
    intro h
    have hp := (markedPhase_mixed_protection p (Z u) false M m _
      (by positivity) hMix htJ h).1
    apply hp <;> dsimp only [k,t] <;> omega
  let G (s : ℝ) := ((F^[k]) (Z s)).2
  have hg : Continuous G :=
    continuous_snd.comp ((F.continuous.iterate _).comp
      (((AddCircle.continuous_mk' (1:ℝ)).sub continuous_const).prodMk continuous_const))
  have hSub : S ⊆ {v : ℝ | (b⁻¹)^6≤verticalWeight (G v)} := by
    intro v hv
    have hseed : Z v∈criticalForwardSeed b p (secondHigherCritical b p M m) n :=
      forwardPhaseSeed_mem b p _ n hv.2 hx
    have hnot := thirdForwardSplit_precursor_not_expanding b α τ hb hτ hM hm hn hL hH hc _ hseed
    change ¬ verticalWeight (G v) ≤ (b⁻¹)^6 at hnot
    exact le_of_lt (lt_of_not_ge hnot)
  have hpre : (b⁻¹)^6 ≤ verticalWeight (G u) := closure_minimal hSub
    (isClosed_le continuous_const (verticalWeight_continuous.comp hg)) hu
  have hpost := firstScale_trapping_interior_of_weight b hb₀ (by linarith) α τ
    (phaseOrbit p (Z u).1 k) (G u) hOrd hpre
  change ((F^[n-m]) (Z u)).2∈interior (firstContracting b)
  rw [show n-m=k+1 by dsimp only [k]; omega]
  have hstep := baseReturn_succ_fiber p (Z u).1 (Z u).2 k
  rw [Prod.mk.eta] at hstep
  rw [hstep]
  exact hpost

#print axioms thirdForwardSplit_precursor_not_expanding
#print axioms thirdForwardSplit_mem_interior_on_parentClosure

end
end AutonomousStrange.BaseProjective
