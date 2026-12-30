module

public import Witness.NormalExtension

@[expose] public section

open scoped BigOperators
open Set
namespace HS.AlmostSimple
noncomputable section

variable {X : Type} [Group X] [Finite X]

theorem order_of_index (H : Subgroup X) : Nat.card X / H.index = Nat.card H := by
  have hpos : 0 < H.index := Nat.card_pos
  rw [← H.index_mul_card, Nat.mul_div_cancel_left _ hpos]

/-- Summing orders just once is the same as summing reciprocal indices
just once. A supplied finite order set can therefore overcount the
actual proper subgroup orders. -/
theorem kernelMass_le_order_sum (allowed : Finset ℕ)
    (hAllowed : ∀ H : Subgroup X, H ≠ ⊤ → Nat.card H ∈ allowed) :
    kernelMass X ≤ (∑ a ∈ allowed, (a : ℚ)) / (Nat.card X : ℚ) := by
  classical
  let f (i : ℕ) := Nat.card X / i
  have hmap : (properIndices X).image f ⊆ allowed := by
    rintro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hlt,H,rfl⟩ := (mem_properIndices X i).mp hi
    change Nat.card X / H.index ∈ _
    rw [order_of_index]
    exact hAllowed H (fun he => (ne_of_gt hlt) (Subgroup.index_eq_one.mpr he))
  have hInj : (↑(properIndices X) : Set ℕ).InjOn f := by
    intro i hi j hj he
    obtain ⟨_,H,rfl⟩ := (mem_properIndices X i).mp hi
    obtain ⟨_,K,rfl⟩ := (mem_properIndices X j).mp hj
    dsimp [f] at he
    rw [order_of_index,order_of_index] at he
    have h1 := H.index_mul_card
    have h2 := K.index_mul_card
    rw [he] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
  have heq : kernelMass X = (∑ i ∈ (properIndices X).image f, (i : ℚ)) / (Nat.card X : ℚ) := by
    rw [Finset.sum_image hInj, Finset.sum_div]
    unfold kernelMass
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hlt,H,rfl⟩ := (mem_properIndices X i).mp hi
    change (1:ℚ)/(H.index : ℚ) = ((Nat.card X / H.index : ℕ) : ℚ)/(Nat.card X : ℚ)
    rw [order_of_index]
    have hg : (0:ℚ)<Nat.card X := by exact_mod_cast (Nat.card_pos (α := X))
    have hh : (0:ℚ)<H.index := by exact_mod_cast (show 0<H.index from Nat.card_pos)
    apply (div_eq_div_iff hh.ne' hg.ne').mpr
    have h : (H.index : ℚ) * (Nat.card H : ℚ)=(Nat.card X : ℚ) := by exact_mod_cast H.index_mul_card
    simpa [mul_comm] using h.symm
  rw [heq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)

/-- Equation (4), the divisor-tail bound in the manuscript. -/
theorem kernelMass_le_divisor_tail (m : ℕ)
    (hm : ∀ H : Subgroup X, H ≠ ⊤ → m ≤ H.index) :
    kernelMass X ≤
      (∑ a ∈ (Nat.card X).divisors.filter (fun a => a*m ≤ Nat.card X), (a : ℚ)) / (Nat.card X : ℚ) := by
  apply kernelMass_le_order_sum
  intro H hH
  apply Finset.mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card, Nat.card_pos.ne'⟩,?_⟩
  exact (Nat.mul_le_mul_left _ (hm H hH)).trans_eq H.card_mul_index

/-- Equation (5), the divisor-union bound from maximal subgroup orders.
It uses only the supplied table coverage, not an assertion that the table
classifies the subgroups inside Lean. -/
theorem kernelMass_le_maximal_order_union (V : Finset ℕ)
    (hV : ∀ H : Subgroup X, IsCoatom H → Nat.card H ∈ V) :
    kernelMass X ≤ (∑ a ∈ V.biUnion Nat.divisors, (a : ℚ)) / (Nat.card X : ℚ) := by
  classical
  letI := Fintype.ofFinite (Subgroup X)
  apply kernelMass_le_order_sum
  intro H hH
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  exact Finset.mem_biUnion.mpr ⟨Nat.card K, hV K hK,
    Nat.mem_divisors.mpr ⟨Subgroup.card_dvd_of_le hle, Nat.card_pos.ne'⟩⟩

#print axioms kernelMass_le_order_sum
#print axioms kernelMass_le_divisor_tail
#print axioms kernelMass_le_maximal_order_union

end
end HS.AlmostSimple
