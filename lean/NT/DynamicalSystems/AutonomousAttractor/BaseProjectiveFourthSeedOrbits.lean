import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthMixedSeparation
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveOrderedItinerary

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

def fourthLegSize (M m n : ℕ) : Fin 3→ℕ := ![M,m,n]

def fourthLegHorizon (L H Q : ℕ) : Fin 3→ℕ := ![L,H,Q]

def fourthLegRegion (b : ℝ) (p : Parameter) (M m : ℕ) : Fin 3→Set UnitAddCircle :=
  ![firstCritical b p.2.2,closure (firstHigherCritical b p M),closure (secondHigherCritical b p M m)]

def fourthLegMark (b : ℝ) (p : Parameter) (M m : ℕ) (z : Torus) (inverse : Bool)
    (a : Fin 3) (i : ℕ) : Prop :=
  let θ := markedPhase p z inverse i
  ![θ∈firstCritical b p.2.2 ∧ θ∉closure (firstHigherCritical b p M),
    θ∈closure (firstHigherCritical b p M) ∧ θ∉closure (secondHigherCritical b p M m),
    θ∈closure (secondHigherCritical b p M m)] a

theorem fourthLegMark_mem (b : ℝ) (p : Parameter) (M m : ℕ) (z : Torus) (inverse : Bool)
    (a : Fin 3) (i : ℕ) (hi : fourthLegMark b p M m z inverse a i) :
    markedPhase p z inverse i∈fourthLegRegion b p M m a := by
  fin_cases a
  · exact hi.1
  · exact hi.1
  · exact hi

/-- Each earlier marked region still has its full separation
horizon, with boundary phases included at the upper levels. -/
theorem fourthLegRegion_noShortReturn (b : ℝ) (p : Parameter) (hb : 0 < b)
    {M m n L H Q : ℕ} (hI : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) L)
    (hs : ThirdSeedSeparationData b p M m n L H Q) (a : Fin 3) :
    ∀ k : ℕ, 0 < k → k ≤ fourthLegHorizon L H Q a →
      ∀ x∈fourthLegRegion b p M m a, ∀ y∈fourthLegRegion b p M m a,
        y≠x+(k:ℤ) • (p.1:UnitAddCircle) := by
  have hw₁ := firstHigherWidth_pos b hb M
  have hw₂ := secondBaseDiameter_pos b hb m
  fin_cases a
  · exact hI
  · exact noShortReturn_closure_of_separation (firstHigherCritical b p M) _ _
      (by positivity : 0 < 10*firstHigherWidth b M) H hs.firstSelf
  · exact noShortReturn_closure_of_separation (secondHigherCritical b p M m) _ _
      (by positivity : 0 < 10*secondBaseDiameter b m) Q hs.secondSelf

/-- Positive mixed separation also gives both windows for closed
upper and lower phase regions. -/
theorem mixedSeedGap.closure_both {A B : Set UnitAddCircle} {ω : UnitAddCircle}
    {h : ℕ} {m : ℤ} {ε : ℝ} (hε : 0 < ε) (hg : mixedSeedGap A B ω h m ε) :
    mixedSeedGap (closure A) (closure B) ω h m (ε/2/2) :=
  mixedSeedGap.closure_right (by positivity) (mixedSeedGap.closure_left hε hg)

/-- At a terminal mark a positive mixed gap at the seed return
rules out any lower mark too early to have its required lead. -/
theorem itineraryLead_of_terminal_mixed (p : Parameter) (z : Torus) (inverse : Bool)
    {J I : Set UnitAddCircle} (s q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hmix : mixedSeedGap J I (p.1:UnitAddCircle) s q ε) {i : ℕ}
    (ht : markedPhase p z inverse (thirdLegEnd q inverse)∈J)
    (hi : markedPhase p z inverse i∈I) :
    itineraryLead s inverse ≤ i := by
  by_contra! hn
  have hprot := (markedPhase_mixed_protection p z inverse s q ε hε hmix ht hi).1
  apply hprot <;> cases inverse <;>
    simp only [itineraryLead,thirdLegEnd,Bool.false_eq_true,if_false,if_true] at hn ⊢ <;> omega

/-- At the shorter-strip split the preceding mixed window clears
any still-active lower excursion cover. -/
theorem itinerary_split_clear_of_terminal_mixed (p : Parameter) (z : Torus) (inverse : Bool)
    {J I : Set UnitAddCircle} (s n q : ℕ) (hn : n < q) (ε : ℝ) (hε : 0 < ε)
    (hmix : mixedSeedGap J I (p.1:UnitAddCircle) s n ε) {i : ℕ}
    (ht : markedPhase p z inverse (thirdLegEnd q inverse)∈J)
    (hi : markedPhase p z inverse i∈I) (his : i < q-n) :
    i+itineraryRecovery s inverse ≤ q-n := by
  by_contra! hbad
  have hprot := (markedPhase_mixed_protection p z inverse s n ε hε hmix ht hi).1
  apply hprot <;> cases inverse <;>
    simp only [itineraryRecovery,thirdLegEnd,Bool.false_eq_true,if_false,if_true] at hbad ⊢ <;> omega

/-- A mark about to recover has a good earlier fiber and the
collision obstruction. These facts are also useful before its final
ordinary step, when full recovery is not yet due. -/
def fourthLegBeforeRecovery (b : ℝ) (p : Parameter) (M m n : ℕ)
    (z : Torus) (inverse : Bool) (t : ℕ) : Prop :=
  let S := fourthLegSize M m n
  let mark := fourthLegMark b p M m z inverse
  let R := excursionRecovery S (itineraryOffset inverse)
  ∀ a i, mark a i → i+R a ≤ t → ClearAt mark R (i+R a) →
    let v := collisionPoint p z inverse i
    itineraryLead (S a) inverse ≤ i ∧
    itineraryGood b p z inverse (i-itineraryLead (S a) inverse) ∧
    ¬ ((((baseReturn p).symm^[S a-1]) v).2∈firstContracting b ∧
       (((baseReturn p)^[S a+1]) v).2∈firstExpanding b)

/-- The three literal earlier levels supply all the phase, spacing
and obstruction hypotheses of the ordered orbit rule. -/
theorem fourthLeg_orbit_control (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (hQ : 2*n ≤ Q)
    (z : Torus) (inverse : Bool) (t : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := fourthLegSize M m n
    let D := fourthLegHorizon L H Q
    let mark := fourthLegMark b p M m z inverse
    let R := excursionRecovery S (itineraryOffset inverse)
    let good := itineraryGood b p z inverse
    ThirdOverlapOrbitControl b p M m n L H →
    ThirdSeedSeparationData b p M m n L H Q →
    (∀ a i, i < t → mark a i → itineraryLead (S a) inverse ≤ i) →
    (∀ i < t, markedPhase p z inverse i∉closure (thirdHigherCritical b p M m n)) →
    good 0 → (∀ k ≤ t, ClearAt mark R k → good k) ∧
      (excursionBadCount t good ≤ ∑ a, (t/(D a+1)+1)*R a) ∧
      fourthLegBeforeRecovery b p M m n z inverse t := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  let I := firstCritical b τ
  let J := firstHigherCritical b p M
  let K := secondHigherCritical b p M m
  let S := fourthLegSize M m n
  let D := fourthLegHorizon L H Q
  let C := fourthLegRegion b p M m
  let mark := fourthLegMark b p M m z inverse
  let good := itineraryGood b p z inverse
  intro hc hs hfirst hNo hstart
  have hS (a : Fin 3) : 0 < S a := by
    fin_cases a
    · exact hM
    · exact hM.trans hm
    · exact (hM.trans hm).trans hn
  have hD (a : Fin 3) : 2*S a ≤ D a := by
    fin_cases a
    · change 2*M ≤ L
      omega
    · change 2*m ≤ H
      omega
    · exact hQ
  have hW₁ := firstHigherWidth_pos b hb₀ M
  have hW₂ := secondBaseDiameter_pos b hb₀ m
  have hNR := fourthLegRegion_noShortReturn b p hb₀ hc.earlier.initialLong hs
  have hMix (a c : Fin 3) (hca : c < a) :
      ∃ ε>0, mixedSeedGap (C a) (C c) ω (S c) (S a) ε := by
    fin_cases a <;> fin_cases c <;> first | contradiction | skip
    · exact ⟨(1/(2*b))/2,by positivity,mixedSeedGap.closure_left (by positivity) hs.secondMixed⟩
    · exact ⟨(1/(2*b))/2,by positivity,mixedSeedGap.closure_left (by positivity) hs.thirdInitialMixed⟩
    · exact ⟨firstHigherWidth b M/2/2,by positivity,mixedSeedGap.closure_both hW₁ hs.thirdFirstMixed⟩
  have hNoMark (i : ℕ) (_ : i < t) (hh : ∀ a, ¬mark a i) :
      markedPhase p z inverse i∉I := by
    intro hI
    by_cases hK : markedPhase p z inverse i∈closure K
    · exact hh 2 hK
    by_cases hJ : markedPhase p z inverse i∈closure J
    · exact hh 1 ⟨hJ,hK⟩
    · exact hh 0 ⟨hI,hJ⟩
  have hOb (a : Fin 3) (i : ℕ) (hi : i < t) (ha : mark a i) :
      let v := collisionPoint p z inverse i
      ¬ ((((baseReturn p).symm^[S a-1]) v).2∈firstContracting b ∧
         (((baseReturn p)^[S a+1]) v).2∈firstExpanding b) := by
    let v := collisionPoint p z inverse i
    have hv := collisionPoint_phase p z inverse i
    fin_cases a
    · exact firstCritical_excursion_obstruction b α τ hb hτ hM hc.earlier.initial v
        (hv ▸ ha.1) (hv ▸ ha.2)
    · exact firstHigherClosure_excursion_obstruction b α τ hb hτ hM hm (by omega) hc.earlier v
        (hv ▸ ha.1) (hv ▸ ha.2)
    · exact secondHigherClosure_excursion_obstruction b α τ hb hτ hM hm hn hL hH hc v
        (hv ▸ ha) (hv ▸ hNo i hi)
  obtain ⟨hg,hnc,hbefore⟩ := ordered_itinerary_control b α τ hb z inverse t C S D mark rfl
    hS hD hNR hMix (fourthLegMark_mem b p M m z inverse) hNoMark hfirst hOb hstart
  refine ⟨hg,hnc,?_⟩
  intro a i hi ht hclear
  have hi' : i < t := by unfold excursionRecovery at ht; omega
  exact ⟨hfirst a i hi' hi,hg _ (Nat.sub_le _ _ |>.trans hi'.le) (hbefore a i hi ht hclear),
    hOb a i hi' hi⟩

#print axioms fourthLegMark_mem
#print axioms fourthLegRegion_noShortReturn
#print axioms mixedSeedGap.closure_both
#print axioms itineraryLead_of_terminal_mixed
#print axioms itinerary_split_clear_of_terminal_mixed
#print axioms fourthLeg_orbit_control

end
end AutonomousStrange.BaseProjective
