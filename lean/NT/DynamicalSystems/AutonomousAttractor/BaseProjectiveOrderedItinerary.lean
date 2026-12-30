import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdLegControl
import NT.DynamicalSystems.AutonomousAttractor.OrderedExcursions

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- A noncritical marked phase preserves the good band in either
direction, using the forward-input convention for the phase. -/
theorem itinerary_ordinary_step (b α τ : ℝ) (hb : 24 ≤ b) (z : Torus)
    (inverse : Bool) (i : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    markedPhase p z inverse i ∉ firstCritical b τ →
    itineraryGood b p z inverse i → itineraryGood b p z inverse (i+1) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  cases inverse
  · intro hI hg
    change (((baseReturn p)^[i+1]) z).2 ∈ firstContracting b
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_succ_fiber]
    exact firstFiber_forward_traps b hb₀ (by linarith) α τ hI hg
  · intro hI hg
    change (((baseReturn p).symm^[i+1]) z).2 ∈ firstExpanding b
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_symm_succ_fiber]
    exact firstFiber_backward_traps b hb₀ (by linarith) α τ hI hg

/-- From actual phase separation and a collision obstruction at every
mark, obtain recovery and a summed excursion count on the actual
forward or inverse orbit for any finite ordered family of levels. -/
theorem ordered_itinerary_control {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (z : Torus) (inverse : Bool) (t : ℕ)
    (level : ι→Set UnitAddCircle) (size horizon : ι→ℕ) (mark : ι→ℕ→Prop)
    (hzero : level ⊥ = firstCritical b τ) (hsize : ∀ a, 0 < size a)
    (hgap : ∀ a, 2*size a ≤ horizon a) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let ω := (α:UnitAddCircle)
    let offset := itineraryOffset inverse
    let R := excursionRecovery size offset
    let good := itineraryGood b p z inverse
    (∀ a, ∀ k : ℕ, 0 < k → k ≤ horizon a →
      ∀ x ∈ level a, ∀ y ∈ level a, y ≠ x+(k:ℤ) • ω) →
    (∀ a c, c < a → ∃ ε>0, mixedSeedGap (level a) (level c) ω (size c) (size a) ε) →
    (∀ a i, mark a i → markedPhase p z inverse i ∈ level a) →
    (∀ i < t, (∀ a, ¬mark a i) → markedPhase p z inverse i ∉ firstCritical b τ) →
    (∀ a i, i < t → mark a i → itineraryLead (size a) inverse ≤ i) →
    (∀ a i, i < t → mark a i →
      let w := collisionPoint p z inverse i
      ¬ ((((baseReturn p).symm^[size a-1]) w).2 ∈ firstContracting b ∧
         (((baseReturn p)^[size a+1]) w).2 ∈ firstExpanding b)) →
    good 0 → (∀ k ≤ t, ClearAt mark R k → good k) ∧
      (excursionBadCount t good ≤ ∑ a, (t/(horizon a+1)+1)*R a) ∧
      ∀ a i, mark a i → i+R a ≤ t → ClearAt mark R (i+R a) →
        ClearAt mark R (i-excursionLead size offset a) := by
  dsimp only
  classical
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let offset := itineraryOffset inverse
  let A := excursionLead size offset
  let R := excursionRecovery size offset
  let D (a : ι) := horizon a+1
  let good := itineraryGood b p z inverse
  intro hNR hMix hmark hNoMark hlead hobs hstart
  have hOff : offset ≤ 1 := by cases inverse <;> simp [offset,itineraryOffset]
  have hD (a : ι) : 2*size a+1 ≤ D a := Nat.succ_le_succ (hgap a)
  have hsep (a : ι) (i j : ℕ) (hij : i < j) (hi : markedPhase p z inverse i ∈ level a)
      (hj : markedPhase p z inverse j ∈ level a) : i+D a ≤ j :=
    markedPhase_spaced p z inverse (level a) (horizon a) (hNR a) hij hi hj
  have hProtection (a c : ι) (hac : c < a) (i j : ℕ) (hi : markedPhase p z inverse i ∈ level a)
      (hj : markedPhase p z inverse j ∈ level c) :
      (j + size a ≤ i + size c → i ≤ j + size a + size c → False) ∧
      (j ≤ i + size a + size c → i + size a ≤ j + size c → False) := by
    obtain ⟨ε,hε,hεGap⟩ := hMix a c hac
    exact markedPhase_mixed_protection p z inverse (size c) (size a) ε hε hεGap hi hj
  have hOrd (a : ι) (i : ℕ) (hi : mark a i) :
      markedPhase p z inverse (i+itineraryRecovery (size a) inverse-1) ∉ firstCritical b τ := by
    intro hlate
    have hlast : markedPhase p z inverse (i+itineraryRecovery (size a) inverse-1) ∈ level ⊥ := by
      rwa [hzero]
    have hsa := hsize a
    by_cases ha : a = ⊥
    · subst a
      have hlt : i < i+itineraryRecovery (size (⊥:ι)) inverse-1 := by
        cases inverse <;> simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] <;> omega
      have hg := hsep ⊥ _ _ hlt (hmark _ _ hi) hlast
      have hd := hD (⊥:ι)
      cases inverse <;> simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] at hg <;> omega
    · have hmin : ⊥ < a := lt_of_le_of_ne bot_le (Ne.symm ha)
      have ho := (hProtection a ⊥ hmin _ _ (hmark a i hi) hlast).2
      have hs₀ := hsize (⊥:ι)
      apply ho <;> cases inverse <;>
        simp only [itineraryRecovery,if_true,if_false,Bool.false_eq_true] <;> omega
  have htrap (i : ℕ) (hi : i < t) (hnone : ∀ a, ¬mark a i) (hg : good i) : good (i+1) :=
    itinerary_ordinary_step b α τ hb z inverse i (hNoMark i hi hnone) hg
  have hrec (a : ι) (i : ℕ) (hi : mark a i) (hiR : i+R a ≤ t) (hg : good (i-A a)) :
      good (i+R a) := by
    have hi' : i < t := by unfold R excursionRecovery at hiR; omega
    exact itinerary_recover b α τ hb z inverse (size a) i (hsize a)
      (hlead a i hi' hi) hg (hobs a i hi' hi) (hOrd a i hi)
  have hSame (a : ι) (i j : ℕ) (hij : i < j) (_ : j < t) (hi : mark a i) (hj : mark a j) :
      i+D a ≤ j := hsep a i j hij (hmark a i hi) (hmark a j hj)
  have hBefore (a c : ι) (hac : c < a) (i j : ℕ) (hi : mark a i) (hj : mark c j) :=
    (hProtection a c hac i j (hmark a i hi) (hmark c j hj)).1
  have hAfter (a c : ι) (hac : c < a) (i j : ℕ) (hi : mark a i) (hj : mark c j) :=
    (hProtection a c hac i j (hmark a i hi) (hmark c j hj)).2
  obtain ⟨hg,hc⟩ := ordered_excursion_control size D offset t hOff hsize hD mark good hstart
    hSame hBefore hAfter htrap hrec
  exact ⟨hg,hc,clearAt_before_ordered_recovery size D offset t hOff hsize hD mark hSame hBefore hAfter⟩

#print axioms itinerary_ordinary_step
#print axioms ordered_itinerary_control

end
end AutonomousStrange.BaseProjective
