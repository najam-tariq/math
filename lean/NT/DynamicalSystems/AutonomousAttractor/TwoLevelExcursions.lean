import NT.DynamicalSystems.AutonomousAttractor.NestedExcursionCount

namespace AutonomousStrange.SeparatedExcursions

open scoped BigOperators

def twoLevelSize (M m : ℕ) (a : Bool) : ℕ := if a then m else M

def twoLevelLead (M m backOffset : ℕ) (a : Bool) : ℕ :=
  twoLevelSize M m a-backOffset

def twoLevelRecovery (M m backOffset : ℕ) (a : Bool) : ℕ :=
  twoLevelSize M m a+1+backOffset

def twoLevelGap (D₀ D₁ : ℕ) (a : Bool) : ℕ := if a then D₁ else D₀

/-- Mixed separation protects two windows about every upper-level
mark. The first window provides the earlier good point for an upper
recovery. The second prevents a lower recovery from improperly
using a point that was still inside a preceding upper excursion. -/
theorem twoLevel_excursion_control {M m D₀ D₁ backOffset n : ℕ}
    (hM : 0 < M) (hm : 0 < m) (hOff : backOffset ≤ 1)
    (hD₀ : 2*M+1 ≤ D₀) (hD₁ : 2*m+1 ≤ D₁)
    (mark : Bool→ℕ→Prop) (good : ℕ→Prop)
    [DecidablePred good] [∀ a, DecidablePred (mark a)]
    (hstart : good 0)
    (hsep : ∀ a i j, i < j → j < n → mark a i → mark a j → i+twoLevelGap D₀ D₁ a ≤ j)
    (hprotect_before : ∀ i j, mark true i → mark false j → j+m ≤ i+M → i ≤ j+m+M → False)
    (hprotect_after : ∀ i j, mark true i → mark false j → j ≤ i+m+M → i+m ≤ j+M → False)
    (htrap : ∀ i < n, (∀ a, ¬mark a i) → good i → good (i+1))
    (hrecover : ∀ a i, mark a i → i+twoLevelRecovery M m backOffset a ≤ n →
      good (i-twoLevelLead M m backOffset a) → good (i+twoLevelRecovery M m backOffset a)) :
    (∀ k ≤ n, ClearAt mark (twoLevelRecovery M m backOffset) k → good k) ∧
      ((Finset.range (n+1)).filter (fun k => ¬good k)).card ≤
        (n/D₀+1)*(M+1+backOffset)+(n/D₁+1)*(m+1+backOffset) := by
  let R := twoLevelRecovery M m backOffset
  let A := twoLevelLead M m backOffset
  let D := twoLevelGap D₀ D₁
  have hR (a : Bool) : 0 < R a := by cases a <;> simp [R,twoLevelRecovery,twoLevelSize]
  have hD (a : Bool) : 0 < D a := by cases a <;> simp [D,twoLevelGap] <;> omega
  have hbefore (a : Bool) (i : ℕ) (hi : mark a i) (hin : i+R a ≤ n)
      (hk : ClearAt mark R (i+R a)) : ClearAt mark R (i-A a) := by
    intro c j hj hjm
    by_contra! hn
    have hji : j < i := by omega
    have hiN : i < n := by have hr := hR a; omega
    have hEnd := hk c j (by omega) hjm
    cases a <;> cases c
    · have hs := hsep false j i hji hiN hjm hi
      simp only [R,A,D,twoLevelRecovery,twoLevelLead,twoLevelGap,twoLevelSize,Bool.false_eq_true,if_false] at *
      omega
    · simp only [R,A,D,twoLevelRecovery,twoLevelLead,twoLevelGap,twoLevelSize,
        Bool.false_eq_true,if_false,if_true] at hj hn hEnd
      exact hprotect_after j i hjm hi (by omega) (by omega)
    · simp only [R,A,D,twoLevelRecovery,twoLevelLead,twoLevelGap,twoLevelSize,
        Bool.false_eq_true,if_false,if_true] at hj hn hEnd
      exact hprotect_before i j hi hjm (by omega) (by omega)
    · have hs := hsep true j i hji hiN hjm hi
      simp only [R,A,D,twoLevelRecovery,twoLevelLead,twoLevelGap,twoLevelSize,if_true] at *
      omega
  have hgood := good_of_clear mark A R good hR hstart htrap hbefore hrecover
  refine ⟨hgood,?_⟩
  have hc := bad_time_count_of_clear mark R D good hD hsep hgood
  rw [show (Finset.univ : Finset Bool)={false,true} by decide,
    Finset.sum_insert (by decide : false∉({true}:Finset Bool)),Finset.sum_singleton] at hc
  exact hc

#print axioms twoLevel_excursion_control

end AutonomousStrange.SeparatedExcursions
