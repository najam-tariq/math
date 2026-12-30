module

public import Witness.ProjectiveThreeFourCyclicRows

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.PSL34

def A₇raw : M := !![0,0,1;1,0,1;0,1,0]
def A₅raw : M := !![0,0,1;1,0,ζ;0,1,ζ]
def A₇ : SL3 := ⟨A₇raw,by decide +kernel⟩
def A₅ : SL3 := ⟨A₅raw,by decide +kernel⟩

private theorem proj_of_order_test {p : ℕ} [Fact p.Prime] {a : SL3} (hp : a.val^p=1)
    (hn : ¬ ∃ c : K, a.val=c • (1:M)) : orderOf (proj a)=p := by
  apply orderOf_eq_prime
  · rw [←map_pow]
    have ha : a^p=1 := by
      apply raw_injective
      rw [map_pow,map_one]
      exact hp
    rw [ha,map_one]
  · intro h
    exact hn (raw_scalar_of_proj_eq (h.trans (map_one proj).symm))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem proj_A₇_order : orderOf (proj A₇)=7 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact proj_of_order_test (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem proj_A₅_order : orderOf (proj A₅)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact proj_of_order_test (by decide +kernel) (by decide +kernel)

-- The two independent finite replays enumerate at most 7·4·64 rows.
set_option maxRecDepth 45000 in
set_option maxHeartbeats 20000000 in
theorem rows₇ : Nat.card (Row 7 A₇raw)=63 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxRecDepth 45000 in
set_option maxHeartbeats 20000000 in
theorem rows₅ : Nat.card (Row 5 A₅raw)=30 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

#print axioms proj_A₇_order
#print axioms proj_A₅_order
#print axioms rows₇
#print axioms rows₅
end HS.AlmostSimple.PSL34
