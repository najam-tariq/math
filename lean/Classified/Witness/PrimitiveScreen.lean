module

public import Witness.LargeCycleIndex
public import Witness.SporadicScreen
public import Witness.Bochert.Base

@[expose] public section

/-! Necessary arithmetic for the index of a maximal subgroup in an
arbitrary finite simple group: group and factorial divisibility,
Bochert's bound, and Jordan's multiple transitivity for large primes. -/
namespace HS.AlmostSimple

noncomputable section
open Function

open Equiv MulAction

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem coatom_size (H : Subgroup G) (hH : IsCoatom H) :
    H.index.factorial ≤ 2 * Nat.card G ∨
    ((H.index+1)/2).factorial * Nat.card G ≤ H.index.factorial := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  haveI : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp
    (Subgroup.one_lt_index_of_ne_top hH.1)
  haveI : IsPreprimitive G (G ⧸ H) := by
    rw [←isCoatom_stabilizer_iff_preprimitive G ((1:G) : G ⧸ H),stabilizer_quotient]
    exact hH
  let ρ := MulAction.toPermHom G (G ⧸ H)
  let f : (G ⧸ H) →ₑ[ρ.rangeRestrict] (G ⧸ H) := ⟨id,fun _ _ => rfl⟩
  have hprim : IsPreprimitive ρ.range (G ⧸ H) :=
    IsPreprimitive.of_surjective (f:=f) Function.surjective_id
  have he : Nat.card ρ.range = Nat.card G :=
    (Nat.card_congr (ρ.ofInjective (cosetAction_injective_of_simple H hH.1)).toEquiv).symm
  by_cases h : alternatingGroup (G ⧸ H) ≤ ρ.range
  · left
    have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h)
    have hx := Nat.mul_le_mul_left 2 hle
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,he] at hx
    exact hx
  · right
    have hle := Lemmata.SmallIndex.Proof.factorial_le_index_of_isPreprimitive hprim h
    have hx := Nat.mul_le_mul_right (Nat.card ρ.range) hle
    rw [ρ.range.index_mul_card,Nat.card_perm,he,←Nat.card_eq_fintype_card] at hx
    exact hx

def possibleMaximal (s m : ℕ) (ps : List ℕ) : Prop :=
  1 < m ∧ m ∣ s ∧ s ∣ m.factorial ∧
    (m.factorial ≤ 2*s ∨ ((m+1)/2).factorial*s ≤ m.factorial) ∧
    ∀ p ∈ ps, Nat.Prime p → p ∣ s → p < m → m < 2*p → m.descFactorial (m-p+1) ∣ s

instance (s m : ℕ) (ps : List ℕ) : Decidable (possibleMaximal s m ps) := by
  unfold possibleMaximal
  infer_instance

theorem possible_of_maximal (ps : List ℕ) (H : Subgroup G) (hH : IsCoatom H) :
    possibleMaximal (Nat.card G) H.index ps :=
  ⟨Subgroup.one_lt_index_of_ne_top hH.1,H.index_dvd_card,
    card_dvd_index_factorial_of_simple H hH.1,coatom_size H hH,
    fun _ _ hp hd hl hh => coatom_divisibility H hH hp hd hl hh⟩

theorem floor_of_maximal {s m : ℕ} {ps : List ℕ} (hs : Nat.card G = s)
    (h : ∀ i ∈ List.range m, ¬ possibleMaximal s i ps) (H : Subgroup G) (hH : H ≠ ⊤) :
    m ≤ H.index := by
  classical
  letI := Fintype.ofFinite (Subgroup G)
  obtain ⟨K,hK,hHK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  by_contra! hl
  have hk := (Subgroup.index_antitone hHK).trans_lt hl
  exact h _ (List.mem_range.mpr hk) (hs ▸ possible_of_maximal ps K hK)

#print axioms coatom_size
#print axioms floor_of_maximal
def AtlasRow.more_orders : List AtlasRow := [.M22,.J2,.HS,.ON,.HN,.Th,.J4]

set_option maxHeartbeats 2400000 in
theorem AtlasRow.primitive_check :
    ∀ r ∈ AtlasRow.more_orders, ∀ k ∈ List.range r.floorIndex,
      ¬ possibleMaximal r.size k (r.doubledFactors.map Prod.fst) := by decide +kernel

omit [IsSimpleGroup G] in
theorem AtlasRow.extension_primitive (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (r : AtlasRow) (hr : r ∈ AtlasRow.more_orders) (hs : Nat.card N = r.size)
    (hq : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G :=
  AtlasRow.checked_extension N r hs hq
    (floor_of_maximal hs (AtlasRow.primitive_check r hr))

#print axioms AtlasRow.primitive_check
#print axioms AtlasRow.extension_primitive

end

end HS.AlmostSimple
