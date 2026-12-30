import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdLegControl

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

def thirdLegEnd (n : ℕ) (inverse : Bool) : ℕ := if inverse then n else n-1

/-- The mixed clearances and all three self-return bounds discharge
the hypotheses for a literal third seed. Both the shorter-strip split
point and the terminal fiber have the correct band. -/
theorem thirdSeed_orbit_control (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (hH : 2*m ≤ H)
    (z : Torus) (inverse : Bool) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let t := thirdLegEnd n inverse
    let mark := thirdLegMark b p M z inverse
    let good := itineraryGood b p z inverse
    let R := twoLevelRecovery M m (itineraryOffset inverse)
    SecondOverlapOrbitControl b p M m L →
    firstHigherSelfSeparation b p M H → secondSeedMixedSeparation b p M m →
    (∀ k : ℕ, 0 < k → k ≤ n →
      ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
        10*secondBaseDiameter b m < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    mixedSeedGap (secondHigherCritical b p M m) (firstCritical b τ) (α:UnitAddCircle) M n (1/(2*b)) →
    mixedSeedGap (secondHigherCritical b p M m) (firstHigherCritical b p M) (α:UnitAddCircle) m n
      (firstHigherWidth b M) →
    good 0 → markedPhase p z inverse t∈secondHigherCritical b p M m →
    good (n-m) ∧ good t ∧
    (∀ k ≤ t, ClearAt mark R k → good k) ∧
    excursionBadCount t good ≤ (t/(L+1)+1)*(R false)+(t/(H+1)+1)*(R true) ∧
    ∀ a i, i<t → mark a i → i+twoLevelGap (L+1) (H+1) a ≤ t := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let I := firstCritical b τ
  let J := firstHigherCritical b p M
  let Q := secondHigherCritical b p M m
  let ω := (α:UnitAddCircle)
  let t := thirdLegEnd n inverse
  let mark := thirdLegMark b p M z inverse
  let good := itineraryGood b p z inverse
  let R := twoLevelRecovery M m (itineraryOffset inverse)
  intro hc hS hMix hT hMix₀ hMix₁ hstart ht
  have htJ0 : markedPhase p z inverse t∈J := secondHigherCritical_subset_first b p M m ht
  have htJ : markedPhase p z inverse t∈closure J := subset_closure htJ0
  have htI : markedPhase p z inverse t∈I := firstHigherCritical_subset_initial b p M htJ0
  have hGap₂ : 0 < 10*secondBaseDiameter b m := by
    have hw := secondBaseDiameter_pos b hb₀ m
    positivity
  have hGap₁ : 0 < firstHigherWidth b M := firstHigherWidth_pos b hb₀ M
  have hNRQ := noShortReturn_closure_of_separation Q ω _ hGap₂ n hT
  have hNRJ := noShortReturn_closure_of_separation J ω (10*firstHigherWidth b M)
    (by positivity : 0 < 10*firstHigherWidth b M) H hS
  have hMix₁' : mixedSeedGap Q (closure J) ω m n (firstHigherWidth b M/2) :=
    mixedSeedGap.closure_right hGap₁ hMix₁
  have hbegin (a : Bool) (i : ℕ) (hi : i<t) (him : mark a i) :
      twoLevelLead M m (itineraryOffset inverse) a ≤ i := by
    by_contra! hsmall
    cases a
    · have hp := (markedPhase_mixed_protection p z inverse M n _ (by positivity) hMix₀ ht him.1).1
      apply hp
      · cases inverse <;>
          simp only [twoLevelLead,twoLevelSize,itineraryOffset,t,thirdLegEnd,
            Bool.false_eq_true,if_false,if_true] at hsmall ⊢ <;> omega
      · cases inverse <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] <;> omega
    · have hpos : 0 < firstHigherWidth b M/2 := by positivity
      have hp := (markedPhase_mixed_protection p z inverse m n _ hpos hMix₁' ht him).1
      apply hp
      · cases inverse <;>
          simp only [twoLevelLead,twoLevelSize,itineraryOffset,t,thirdLegEnd,
            Bool.false_eq_true,if_false,if_true] at hsmall ⊢ <;> omega
      · cases inverse <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] <;> omega
  have hNo (i : ℕ) (hi : i<t) : markedPhase p z inverse i∉closure Q := by
    intro hiQ
    have hgap := markedPhase_spaced p z inverse (closure Q) n hNRQ hi hiQ (subset_closure ht)
    cases inverse <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] at hgap <;> omega
  obtain ⟨hgood,hcount⟩ := thirdLeg_orbit_control b α τ hb hτ hM hm hL hH
    z inverse t hc hS hMix hstart hbegin hNo
  have hsplit : n-m ≤ t := by cases inverse <;>
    simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] <;> omega
  have hEnd : ∀ a i, i<t → mark a i → i+twoLevelGap (L+1) (H+1) a ≤ t := by
    intro a i hi him
    cases a
    · exact markedPhase_spaced p z inverse I L hc.initialLong hi him.1 htI
    · exact markedPhase_spaced p z inverse (closure J) H hNRJ hi him htJ
  have hclearEnd : ClearAt mark R t := by
    intro a i hi him
    have hh := hEnd a i hi him
    cases a <;> cases inverse <;>
      simp only [R,twoLevelGap,twoLevelRecovery,twoLevelSize,itineraryOffset,
        Bool.false_eq_true,if_false,if_true] at hh ⊢ <;> omega
  have hclearSplit : ClearAt mark R (n-m) := by
    intro a i hi him
    have hit : i<t := hi.trans_le hsplit
    cases a
    · by_contra! hbad
      have hp : mixedSeedGap (closure J) I ω M m ((1/(2*b))/2) :=
        mixedSeedGap.closure_left (by positivity : 0<1/(2*b)) hMix
      have hh := (markedPhase_mixed_protection p z inverse M m _ (by positivity) hp htJ him.1).1
      apply hh
      · cases inverse <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] <;> omega
      · cases inverse <;> simp only [R,twoLevelRecovery,twoLevelSize,itineraryOffset,
          t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] at hbad ⊢ <;> omega
    · have hgap := markedPhase_spaced p z inverse (closure J) H hNRJ hit him htJ
      cases inverse <;> simp only [t,thirdLegEnd,R,twoLevelRecovery,twoLevelSize,itineraryOffset,
        Bool.false_eq_true,if_false,if_true] at hgap ⊢ <;> omega
  exact ⟨hgood _ hsplit hclearSplit,hgood _ le_rfl hclearEnd,hgood,hcount,hEnd⟩

/-- Both third seed bands at the split, and the original iterate
identities, give actual nesting of the pre-collision overlaps. -/
theorem thirdOverlap_subset_secondOverlap (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (hH : 2*m ≤ H) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    firstHigherSelfSeparation b p M H → secondSeedMixedSeparation b p M m →
    (∀ k : ℕ, 0 < k → k ≤ n →
      ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
        10*secondBaseDiameter b m < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    mixedSeedGap (secondHigherCritical b p M m) (firstCritical b τ) (α:UnitAddCircle) M n (1/(2*b)) →
    mixedSeedGap (secondHigherCritical b p M m) (firstHigherCritical b p M) (α:UnitAddCircle) m n
      (firstHigherWidth b M) →
    thirdOverlap b p M m n ⊆ secondOverlap b p M m := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  intro hc hS hMix hN hX hY z hz
  have hzI₂ := criticalOverlap_phase_mem b p _ n hz
  have hzJ : z.1∈firstHigherCritical b p M := secondHigherCritical_subset_first b p M m hzI₂
  obtain ⟨x,hx,hxz⟩ := hz.1
  obtain ⟨y,hy,hyz⟩ := hz.2
  let a := (F^[n-m]) x
  let c := (F.symm^[n-m]) y
  have ha : (F^[m-1]) a=z := by
    dsimp only [a]
    rw [← iterate_add_apply,show m-1+(n-m)=n-1 by omega]
    exact hxz
  have hcc : (F.symm^[m+1]) c=z := by
    dsimp only [c]
    rw [← iterate_add_apply,show m+1+(n-m)=n+1 by omega]
    exact hyz
  have hF : a.2∈firstContracting b :=
    (thirdSeed_orbit_control b α τ hb hτ hM hm hn hL hH x false hc hS hMix hN hX hY hx.2 hx.1).1
  have hB : c.2∈firstExpanding b :=
    (thirdSeed_orbit_control b α τ hb hτ hM hm hn hL hH y true hc hS hMix hN hX hY hy.2 hy.1).1
  have hFa : phaseOrbit p a.1 (m-1)=z.1 :=
    (baseReturn_first_iterate p a (m-1)).symm.trans (congrArg Prod.fst ha)
  have hBc : backPhaseOrbit p c.1 (m+1)=z.1 :=
    (baseReturn_symm_first_iterate p c (m+1)).symm.trans (congrArg Prod.fst hcc)
  exact ⟨⟨a,⟨hFa.symm ▸ hzJ,hF⟩,ha⟩,⟨c,⟨hBc.symm ▸ hzJ,hB⟩,hcc⟩⟩

#print axioms thirdSeed_orbit_control
#print axioms thirdOverlap_subset_secondOverlap

end
end AutonomousStrange.BaseProjective
