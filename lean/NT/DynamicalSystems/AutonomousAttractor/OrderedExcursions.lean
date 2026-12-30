import NT.DynamicalSystems.AutonomousAttractor.NestedExcursionCount

namespace AutonomousStrange.SeparatedExcursions

open scoped BigOperators

/-- The lead and recovery windows of an ordered family of levels,
with offset zero for the inverse convention and one for forward. -/
def excursionLead {ι : Type*} (size : ι→ℕ) (offset : ℕ) (a : ι) : ℕ :=
  size a-offset

def excursionRecovery {ι : Type*} (size : ι→ℕ) (offset : ℕ) (a : ι) : ℕ :=
  size a+1+offset

/-- Same-level spacing and the two mixed windows for each ordered
pair suffice to make the required earlier point clear. -/
theorem clearAt_before_ordered_recovery {ι : Type*} [LinearOrder ι]
    (size gap : ι→ℕ) (offset t : ℕ) (hOff : offset ≤ 1) (hsize : ∀ a, 0 < size a)
    (hgap : ∀ a, 2*size a+1 ≤ gap a) (mark : ι→ℕ→Prop)
    (hsep : ∀ a i j, i < j → j < t → mark a i → mark a j → i+gap a ≤ j)
    (hbefore : ∀ a c, c < a → ∀ i j, mark a i → mark c j →
      j+size a ≤ i+size c → i ≤ j+size a+size c → False)
    (hafter : ∀ a c, c < a → ∀ i j, mark a i → mark c j →
      j ≤ i+size a+size c → i+size a ≤ j+size c → False)
    (a : ι) (i : ℕ) (hi : mark a i) (hit : i+excursionRecovery size offset a ≤ t)
    (hc : ClearAt mark (excursionRecovery size offset) (i+excursionRecovery size offset a)) :
    ClearAt mark (excursionRecovery size offset) (i-excursionLead size offset a) := by
  intro c j hj hjm
  by_contra! hn
  have hji : j < i := by unfold excursionLead at hj; omega
  have hi' : i < t := by unfold excursionRecovery at hit; omega
  have hEnd := hc c j (by unfold excursionRecovery; omega) hjm
  have hsa := hsize a
  have hsc := hsize c
  unfold excursionLead at hj hn
  unfold excursionRecovery at hn hEnd
  rcases lt_trichotomy c a with hca | he | hac
  · exact hbefore a c hca i j hi hjm (by omega) (by omega)
  · subst c
    have hs := hsep a j i hji hi' hjm hi
    have hh := hgap a
    omega
  · exact hafter c a hac j i hjm hi (by omega) (by omega)

/-- The clear-time recovery and bad-time bound hold for any finite
ordered family with the same pairwise separation rules. -/
theorem ordered_excursion_control {ι : Type*} [LinearOrder ι] [Fintype ι]
    (size gap : ι→ℕ) (offset t : ℕ) (hOff : offset ≤ 1) (hsize : ∀ a, 0 < size a)
    (hgap : ∀ a, 2*size a+1 ≤ gap a) (mark : ι→ℕ→Prop) (good : ℕ→Prop)
    [DecidablePred good] [∀ a, DecidablePred (mark a)]
    (hstart : good 0)
    (hsep : ∀ a i j, i < j → j < t → mark a i → mark a j → i+gap a ≤ j)
    (hbefore : ∀ a c, c < a → ∀ i j, mark a i → mark c j →
      j+size a ≤ i+size c → i ≤ j+size a+size c → False)
    (hafter : ∀ a c, c < a → ∀ i j, mark a i → mark c j →
      j ≤ i+size a+size c → i+size a ≤ j+size c → False)
    (htrap : ∀ i < t, (∀ a, ¬mark a i) → good i → good (i+1))
    (hrecover : ∀ a i, mark a i → i+excursionRecovery size offset a ≤ t →
      good (i-excursionLead size offset a) → good (i+excursionRecovery size offset a)) :
    (∀ k ≤ t, ClearAt mark (excursionRecovery size offset) k → good k) ∧
      ((Finset.range (t+1)).filter (fun k => ¬good k)).card ≤
        ∑ a, (t/gap a+1)*excursionRecovery size offset a := by
  have hR (a : ι) : 0 < excursionRecovery size offset a := by unfold excursionRecovery; omega
  have hD (a : ι) : 0 < gap a := by have hh := hgap a; omega
  have hgood := good_of_clear mark (excursionLead size offset) (excursionRecovery size offset) good
    hR hstart htrap
    (fun a i hi ht hc => clearAt_before_ordered_recovery size gap offset t hOff hsize hgap mark
      hsep hbefore hafter a i hi ht hc) hrecover
  exact ⟨hgood,bad_time_count_of_clear mark (excursionRecovery size offset) gap good
    hD hsep hgood⟩

#print axioms clearAt_before_ordered_recovery
#print axioms ordered_excursion_control

end AutonomousStrange.SeparatedExcursions
