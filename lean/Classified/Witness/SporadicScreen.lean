module

public import Witness.DoubleSieve

@[expose] public section

/-! Arithmetic in this file uses only the orders in the preceding
file and a (usually much weakened) lower bound for subgroup indices. -/
namespace HS.AlmostSimple

noncomputable section
open Function

namespace AtlasRow

/-- Sufficient lower bound after taking coprimality into account. -/
def floorIndex : AtlasRow → ℕ
  | .M11 => 11
  | .M12 => 11
  | .M22 => 15
  | .M23 => 23
  | .M24 => 23
  | .J1 => 19
  | .J2 => 13
  | .HS => 21
  | .J3 => 19
  | .McL => 25
  | .He => 21
  | .Ru => 31
  | .Suz => 37
  | .ON => 43
  | .Co3 => 31
  | .Co2 => 31
  | .Fi22 => 37
  | .HN => 37
  | .Ly => 67
  | .Th => 49
  | .Fi23 => 67
  | .Co1 => 61
  | .J4 => 61
  | .Fi24 => 103
  | .B => 187
  | .M => 511
  | .Tits => 14

/-- The strongest lower bound supplied by divisibility by a factorial alone. -/
def factorialFloor : AtlasRow → ℕ
  | .M11 => 11
  | .M12 => 11
  | .M22 => 11
  | .M23 => 23
  | .M24 => 23
  | .J1 => 19
  | .J2 => 10
  | .HS => 15
  | .J3 => 19
  | .McL => 15
  | .He => 21
  | .Ru => 29
  | .Suz => 18
  | .ON => 31
  | .Co3 => 23
  | .Co2 => 23
  | .Fi22 => 21
  | .HN => 25
  | .Ly => 67
  | .Th => 31
  | .Fi23 => 27
  | .Co1 => 24
  | .J4 => 43
  | .Fi24 => 36
  | .B => 47
  | .M => 71
  | .Tits => 14

def prefixSize : AtlasRow → ℕ
  | .M11 => 0
  | .M12 => 13
  | .M22 => 36
  | .M23 => 0
  | .M24 => 254
  | .J1 => 0
  | .J2 => 76
  | .HS => 26
  | .J3 => 0
  | .McL => 46
  | .He => 176
  | .Ru => 36
  | .Suz => 92
  | .ON => 50
  | .Co3 => 126
  | .Co2 => 126
  | .Fi22 => 92
  | .HN => 76
  | .Ly => 0
  | .Th => 172
  | .Fi23 => 430
  | .Co1 => 176
  | .J4 => 186
  | .Fi24 => 353
  | .B => 576
  | .M => 1004
  | .Tits => 17

def checkGap (r : AtlasRow) : Bool :=
  (List.range (r.cutoff-r.floorIndex)).all fun j =>
    let m := r.floorIndex + j
    if m ∣ r.size*2 then decide (screens (r.size*2) m r.prefixSize r.doubledFactors) else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem gap_pass (r : AtlasRow) : checkGap r = true := by
  cases r <;> decide +kernel

theorem cover_indices (r : AtlasRow) (m : ℕ) (hm : r.floorIndex ≤ m)
    (hd : m ∣ r.size*2) : ∃ k, screens (r.size*2) m k r.doubledFactors := by
  by_cases ht : r.cutoff ≤ m
  · exact ⟨r.cutoff,r.sieves_large ht⟩
  have hi : m-r.floorIndex ∈ List.range (r.cutoff-r.floorIndex) := List.mem_range.mpr (by omega)
  have he := List.all_eq_true.mp r.gap_pass (m-r.floorIndex) hi
  dsimp only at he
  rw [Nat.add_sub_of_le hm,if_pos hd] at he
  exact ⟨r.prefixSize,of_decide_eq_true he⟩

theorem checked_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (r : AtlasRow) (hs : Nat.card N = r.size)
    (hq : Nat.card (G ⧸ N) ∣ 2)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → r.floorIndex ≤ H.index) :
    CosetIndexRepetition G := by
  obtain ⟨he,hf,_⟩ := of_decide_eq_true r.arithmetic
  exact double_sieve N hq (by rw [hs]) (show 1 < r.floorIndex by cases r <;> decide)
    hm hf he (cover_indices r)

theorem factorial_check (r : AtlasRow) :
    1 < r.factorialFloor ∧ ¬ r.size ∣ Nat.factorial (r.factorialFloor-1) := by
  cases r <;> decide +kernel

theorem factorial_lower {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    (r : AtlasRow) (hs : Nat.card X = r.size) (H : Subgroup X) (hH : H ≠ ⊤) :
    r.factorialFloor ≤ H.index := by
  by_contra! h
  have hd := (card_dvd_index_factorial_of_simple H hH).trans
    (Nat.factorial_dvd_factorial (show H.index ≤ r.factorialFloor-1 by omega))
  rw [hs] at hd
  exact r.factorial_check.2 hd

def by_order : List AtlasRow := [.M11,.M12,.M23,.M24,.J1,.J3,.He,.Ly,.Tits]

theorem by_order_checked (r : AtlasRow) (h : r ∈ by_order) :
    r.floorIndex ≤ r.factorialFloor := by
  exact (show ∀ x ∈ by_order, x.floorIndex ≤ x.factorialFloor by decide) r h

/-- For these nine orders no minimum-index theorem, subgroup table,
or identification of the simple group beyond its order is used. -/
theorem extension_by_order {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] (r : AtlasRow)
    (hr : r ∈ by_order) (hs : Nat.card N = r.size)
    (hq : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G :=
  checked_extension N r hs hq (fun H hH =>
    (r.by_order_checked hr).trans (r.factorial_lower hs H hH))

#print axioms gap_pass
#print axioms checked_extension
#print axioms extension_by_order
end AtlasRow
end

end HS.AlmostSimple
