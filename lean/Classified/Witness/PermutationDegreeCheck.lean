module

public import Witness.SimpleCosetIndex
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.Divisors

@[expose] public section

open Equiv
open scoped BigOperators

namespace HS.AlmostSimple

/-- Below the candidate degree, no set of allowed cycle lengths has both
the required least common multiple and small enough total length. -/
def PermutationDegreeCheck (n cutoff : ℕ) : Prop :=
  ∀ s ∈ (n.divisors.filter (· < cutoff)).powerset,
    s.lcm id = n → cutoff ≤ s.sum id

instance (n cutoff : ℕ) : Decidable (PermutationDegreeCheck n cutoff) := by
  unfold PermutationDegreeCheck
  infer_instance

/-- Distinct cycle lengths suffice to realize the order, and their sum
is no greater than the size of the permutation's domain. -/
theorem permutation_degree_of_check {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) {n cutoff : ℕ} (hOrder : orderOf σ = n)
    (h : PermutationDegreeCheck n cutoff) : cutoff ≤ Fintype.card X := by
  let s := σ.cycleType.toFinset
  have hL : s.lcm id = n := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro d hd
      exact (Equiv.Perm.dvd_of_mem_cycleType (Multiset.mem_toFinset.mp hd)).trans hOrder.dvd
    · rw [← hOrder,← σ.lcm_cycleType]
      apply Multiset.lcm_dvd.mpr
      intro d hd
      exact Finset.dvd_lcm (Multiset.mem_toFinset.mpr hd)
  have hS : s.sum id ≤ σ.cycleType.sum := by
    change (s.val.map id).sum ≤ _
    rw [Multiset.map_id,Multiset.toFinset_val]
    obtain ⟨extra,he⟩ := Multiset.le_iff_exists_add.mp σ.cycleType.dedup_le
    conv_rhs => rw [he,Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hC := hS.trans σ.sum_cycleType_le
  by_contra! hlt
  have hM : s ∈ (n.divisors.filter (· < cutoff)).powerset := by
    apply Finset.mem_powerset.mpr
    intro d hd
    have hcycle := Multiset.mem_toFinset.mp hd
    have hD := (Equiv.Perm.dvd_of_mem_cycleType hcycle).trans hOrder.dvd
    have hn : n ≠ 0 := hOrder ▸ (orderOf_pos σ).ne'
    have hle := (Multiset.le_sum_of_mem hcycle).trans σ.sum_cycleType_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hD,hn⟩,hle.trans_lt hlt⟩
  exact (not_le_of_gt hlt) ((h s hM hL).trans hC)

/-- An element imposing a permutation degree bound imposes the same lower
bound on every proper subgroup index of a finite simple group. -/
theorem index_ge_of_order_degree_check {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (g : G) {n cutoff : ℕ} (ho : orderOf g = n) (hc : PermutationDegreeCheck n cutoff)
    (H : Subgroup G) (hH : H ≠ ⊤) : cutoff ≤ H.index := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  let f := MulAction.toPermHom G (G ⧸ H)
  have hf : orderOf (f g) = n :=
    (orderOf_injective f (cosetAction_injective_of_simple H hH) g).trans ho
  have h := permutation_degree_of_check (f g) hf hc
  rw [← Nat.card_eq_fintype_card] at h
  exact h

#print axioms index_ge_of_order_degree_check

end HS.AlmostSimple
