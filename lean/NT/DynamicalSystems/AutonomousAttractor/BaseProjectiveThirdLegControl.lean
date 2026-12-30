import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMixedItineraryProtection

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

def itineraryGood (b : ℝ) (p : Parameter) (z : Torus) (inverse : Bool) (i : ℕ) : Prop :=
  if inverse then backwardGood b p z i else forwardGood b p z i

def collisionPoint (p : Parameter) (z : Torus) (inverse : Bool) (i : ℕ) : Torus :=
  if inverse then ((baseReturn p).symm^[i+1]) z else ((baseReturn p)^[i]) z

theorem collisionPoint_phase (p : Parameter) (z : Torus) (inverse : Bool) (i : ℕ) :
    (collisionPoint p z inverse i).1=markedPhase p z inverse i := by
  cases inverse
  · exact baseReturn_first_iterate p z i
  · exact baseReturn_symm_first_iterate p z (i+1)

def itineraryLead (s : ℕ) (inverse : Bool) : ℕ := s-(if inverse then 0 else 1)
def itineraryRecovery (s : ℕ) (inverse : Bool) : ℕ := s+1+(if inverse then 0 else 1)

private theorem undo_iterate (F : Torus ≃ₜ Torus) (z : Torus) {d i : ℕ} (hd : d ≤ i) :
    (F.symm^[d]) ((F^[i]) z)=(F^[i-d]) z := by
  conv_lhs => rw [show i=d+(i-d) by omega,iterate_add_apply]
  exact F.left_inv.iterate d _

/-- The same actual-iterate recovery rule applies to either level
and in either time direction, with the appropriate input-phase
convention. -/
theorem itinerary_recover (b α τ : ℝ) (hb : 24 ≤ b) (z : Torus)
    (inverse : Bool) (s i : ℕ) (hs : 0 < s) (hlead : itineraryLead s inverse ≤ i) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let w := collisionPoint p z inverse i
    itineraryGood b p z inverse (i-itineraryLead s inverse) →
    (¬ ((((baseReturn p).symm^[s-1]) w).2∈firstContracting b ∧
        (((baseReturn p)^[s+1]) w).2∈firstExpanding b)) →
    markedPhase p z inverse (i+itineraryRecovery s inverse-1)∉firstCritical b τ →
    itineraryGood b p z inverse (i+itineraryRecovery s inverse) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  cases inverse
  · intro hgood hObst hOrd
    let w := (F^[i]) z
    have hC : ((F.symm^[s-1]) w).2∈firstContracting b := by
      dsimp only [w]
      rw [undo_iterate F z (by simpa only [itineraryLead,Bool.false_eq_true,if_false] using hlead)]
      exact hgood
    have he : ((F^[i+(s+1)]) z).2∉firstExpanding b := by
      intro hE
      apply hObst
      refine ⟨hC,?_⟩
      change ((F^[s+1]) ((F^[i]) z)).2∈firstExpanding b
      rw [← iterate_add_apply,add_comm (s+1) i]
      exact hE
    have hOrd' : phaseOrbit p z.1 (i+(s+1))∉firstCritical b τ := by
      change phaseOrbit p z.1 (i+itineraryRecovery s false-1)∉firstCritical b τ at hOrd
      simpa only [show i+itineraryRecovery s false-1=i+(s+1) by
        simp only [itineraryRecovery,Bool.false_eq_true,if_false]; omega] using hOrd
    change ((F^[i+itineraryRecovery s false]) z).2∈firstContracting b
    rw [show i+itineraryRecovery s false=(i+(s+1))+1 by rfl]
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_succ_fiber]
    exact interior_subset (firstScale_trapping_interior b hb₀ (by linarith) α τ _ _ hOrd' he)
  · intro hgood hObst hOrd
    let w := (F.symm^[i+1]) z
    have hlead' : s ≤ i := by simpa only [itineraryLead,if_true,Nat.sub_zero] using hlead
    have hE : ((F^[s+1]) w).2∈firstExpanding b := by
      change ((F.symm.symm^[s+1]) ((F.symm^[i+1]) z)).2∈firstExpanding b
      rw [undo_iterate F.symm z (by omega : s+1 ≤ i+1),
        show (i+1)-(s+1)=i-s by omega]
      exact hgood
    have hc : ((F.symm^[i+s]) z).2∉firstContracting b := by
      intro hC
      apply hObst
      refine ⟨?_,hE⟩
      change ((F.symm^[s-1]) ((F.symm^[i+1]) z)).2∈firstContracting b
      rw [← iterate_add_apply,show s-1+(i+1)=i+s by omega]
      exact hC
    have hOrd' : backPhaseOrbit p z.1 (i+s+1)∉firstCritical b τ := by
      change backPhaseOrbit p z.1 (i+itineraryRecovery s true-1+1)∉firstCritical b τ at hOrd
      simpa only [show i+itineraryRecovery s true-1+1=i+s+1 by
        simp only [itineraryRecovery,if_true,Nat.add_zero]; omega] using hOrd
    change ((F.symm^[i+itineraryRecovery s true]) z).2∈firstExpanding b
    rw [show i+itineraryRecovery s true=(i+s)+1 by
      simp only [itineraryRecovery,if_true,Nat.add_zero]; omega]
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_symm_succ_fiber]
    by_contra hn
    have hp := interior_subset (firstScale_trapping_interior b hb₀ (by linarith)
      α τ _ _ hOrd' hn)
    change fiberForward p _ (fiberBackward p _ _)∈firstContracting b at hp
    rw [fiberForward_backward] at hp
    exact hc hp

def thirdLegMark (b : ℝ) (p : Parameter) (M : ℕ) (z : Torus)
    (inverse a : Bool) (i : ℕ) : Prop :=
  let θ := markedPhase p z inverse i
  if a then θ∈closure (firstHigherCritical b p M)
  else θ∈firstCritical b p.2.2 ∧ θ∉closure (firstHigherCritical b p M)

def itineraryOffset (inverse : Bool) : ℕ := if inverse then 0 else 1

/-- The two-level estimate for an actual torus itinerary, before
specializing its start and terminal phases to the third seeds. -/
theorem thirdLeg_orbit_control (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m L H : ℕ} (hM : 0 < M) (hm : M < m) (hL : 7*(M+2) ≤ L) (hH : 2*m ≤ H)
    (z : Torus) (inverse : Bool) (t : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let mark := thirdLegMark b p M z inverse
    let good := itineraryGood b p z inverse
    let R := twoLevelRecovery M m (itineraryOffset inverse)
    SecondOverlapOrbitControl b p M m L →
    firstHigherSelfSeparation b p M H → secondSeedMixedSeparation b p M m →
    good 0 →
    (∀ a i, i < t → mark a i → twoLevelLead M m (itineraryOffset inverse) a ≤ i) →
    (∀ i < t, markedPhase p z inverse i∉closure (secondHigherCritical b p M m)) →
    (∀ k ≤ t, ClearAt mark R k → good k) ∧
    excursionBadCount t good ≤ (t/(L+1)+1)*(R false)+(t/(H+1)+1)*(R true) := by
  classical
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let J := firstHigherCritical b p M
  let I := firstCritical b τ
  let ω := (α:UnitAddCircle)
  let mark := thirdLegMark b p M z inverse
  let good := itineraryGood b p z inverse
  let offset := itineraryOffset inverse
  let R := twoLevelRecovery M m offset
  let A := twoLevelLead M m offset
  intro hc hSep hMix hstart hfirst hNo
  have hOff : offset ≤ 1 := by cases inverse <;> simp [offset,itineraryOffset]
  have hsJ : closure J⊆I := firstHigherClosure_subset_initial b α τ hb hτ hM hc.initial
  have hf0 (i : ℕ) (hi : mark false i) : markedPhase p z inverse i∈I := hi.1
  have hf1 (i : ℕ) (hi : mark true i) : markedPhase p z inverse i∈closure J := hi
  have hNRJ := noShortReturn_closure_of_separation J ω (10*firstHigherWidth b M)
    (by have hw := firstHigherWidth_pos b hb₀ M; positivity) H hSep
  have hgap (a : Bool) (i j : ℕ) (hij : i < j) (_ : j < t) (hi : mark a i) (hj : mark a j) :
      i+twoLevelGap (L+1) (H+1) a ≤ j := by
    cases a
    · exact markedPhase_spaced p z inverse I L hc.initialLong hij hi.1 hj.1
    · exact markedPhase_spaced p z inverse (closure J) H hNRJ hij hi hj
  have hMix' : mixedSeedGap (closure J) I ω M m ((1/(2*b))/2) :=
    mixedSeedGap.closure_left (by positivity : 0 < 1/(2*b)) hMix
  have hProtection (i j : ℕ) (hi : mark true i) (hj : markedPhase p z inverse j∈I) :
      (j+m ≤ i+M → i ≤ j+m+M → False) ∧
      (j ≤ i+m+M → i+m ≤ j+M → False) :=
    markedPhase_mixed_protection p z inverse M m _ (by positivity) hMix' hi hj
  have htrap (i : ℕ) (_ : i < t) (hN : ∀ a, ¬mark a i) (hg : good i) : good (i+1) := by
    have hI : markedPhase p z inverse i∉I := by
      intro hh
      by_cases hJ : markedPhase p z inverse i∈closure J
      · exact hN true hJ
      · exact hN false ⟨hh,hJ⟩
    cases inverse
    · change (((baseReturn p)^[i+1]) z).2∈firstContracting b
      obtain ⟨θ,x⟩ := z
      rw [baseReturn_succ_fiber]
      exact firstFiber_forward_traps b hb₀ (by linarith) α τ hI hg
    · change (((baseReturn p).symm^[i+1]) z).2∈firstExpanding b
      obtain ⟨θ,x⟩ := z
      rw [baseReturn_symm_succ_fiber]
      exact firstFiber_backward_traps b hb₀ (by linarith) α τ hI hg
  have hrec (a : Bool) (i : ℕ) (hi : mark a i) (hiN : i+R a ≤ t)
      (hg : good (i-A a)) : good (i+R a) := by
    have hR : 0 < R a := by cases a <;> simp [R,twoLevelRecovery,twoLevelSize]
    have hit : i < t := by omega
    let w := collisionPoint p z inverse i
    have hphase : w.1=markedPhase p z inverse i := collisionPoint_phase p z inverse i
    cases a
    · have hA : A false=itineraryLead M inverse := rfl
      have hR' : R false=itineraryRecovery M inverse := by
        cases inverse <;> rfl
      rw [hA] at hg
      rw [hR']
      have hiBand : w.1∈I := hphase ▸ hi.1
      have hiNo : w.1∉closure J := hphase ▸ hi.2
      apply itinerary_recover b α τ hb z inverse M i hM (hA ▸ hfirst false i hit hi) hg
        (firstCritical_excursion_obstruction b α τ hb hτ hM hc.initial w hiBand hiNo)
      intro hLate
      have hh : i < i+itineraryRecovery M inverse-1 := by
        cases inverse <;> simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] <;> omega
      have hgap' := markedPhase_spaced p z inverse I L hc.initialLong hh hi.1 hLate
      cases inverse <;> simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] at hgap' <;> omega
    · have hA : A true=itineraryLead m inverse := rfl
      have hR' : R true=itineraryRecovery m inverse := by cases inverse <;> rfl
      rw [hA] at hg
      rw [hR']
      have hiBand : w.1∈closure J := hphase ▸ hi
      have hiNo : w.1∉closure (secondHigherCritical b p M m) := hphase ▸ hNo i hit
      apply itinerary_recover b α τ hb z inverse m i (by omega) (hA ▸ hfirst true i hit hi) hg
        (firstHigherClosure_excursion_obstruction b α τ hb hτ hM hm hL hc w hiBand hiNo)
      intro hLate
      apply (hProtection i (i+itineraryRecovery m inverse-1) hi hLate).2
      · cases inverse <;> simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] <;> omega
      · cases inverse <;> simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] <;> omega
  exact twoLevel_excursion_control hM (by omega : 0 < m) hOff
    (by omega : 2*M+1 ≤ L+1) (by omega : 2*m+1 ≤ H+1) mark good hstart hgap
    (fun i j hi hj => (hProtection i j hi hj.1).1)
    (fun i j hi hj => (hProtection i j hi hj.1).2) htrap hrec

#print axioms itinerary_recover
#print axioms thirdLeg_orbit_control

end
end AutonomousStrange.BaseProjective
