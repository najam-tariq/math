module

public import Bridge.NamedOrders
import Bridge.Largest
import Bridge.Outer

public section
namespace HS.Classified
open TauCeti
set_option maxRecDepth 8192

theorem outCard_two {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hn : ∃ a b : S, ¬ Commute a b) {s : SporadicName}
    (e : S ≃* s.Group) (hs : s ≠ .ONan) : outCard S ∣ 2 := by
  obtain ⟨u⟩ := native_equivalence e
  have hi : outCard S ≤ 2 := generic_outer hn s u hs
  have hp : 0 < outCard S := Nat.pos_of_ne_zero
    (MulAut.conj : S →* MulAut S).range.index_ne_zero_of_finite
  have hc : outCard S = 1 ∨ outCard S = 2 := by omega
  rcases hc with h|h <;> rw [h] <;> decide

theorem outCard_four {S : Type} [Group S] (e : S ≃* SporadicName.ONan.Group) :
    outCard S ∣ 4 := by
  obtain ⟨u⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .ONan
  exact on_outer (e.trans u.symm)

#print axioms outCard_two
#print axioms outCard_four
end HS.Classified
