module

public import Witness.AlternatingSimpleAll
public import Witness.SocleOuter

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation centralizing all even permutations fixes every
letter: for a moved letter choose a triple containing it and
excluding its image. Conjugation cannot preserve that triple. -/
theorem alternating_centralizer_in_symmetric_trivial (hn : 4 ≤ Fintype.card α)
    (g : Perm α) (h : ∀ a : alternatingGroup α, Commute g (a : Perm α)) : g = 1 := by
  ext i
  change g i = i
  by_contra hgi
  have hcard₂ := Finset.card_insert_le (a := i) ({g i} : Finset α)
  rw [Finset.card_singleton] at hcard₂
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,g i} : Finset α)) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  have hij : i ≠ j := fun he => hj (by simp [← he])
  have hcard₃ := Finset.card_insert_le (a := j) ({i,g i} : Finset α)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({j,i,g i} : Finset α)) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  have hik : i ≠ k := fun he => hk (by simp [← he])
  have hjk : j ≠ k := fun he => hk (by simp [← he])
  let a : alternatingGroup α :=
    ⟨swap i j * swap j k, mul_mem_alternatingGroup_of_isSwap
      (swap_isSwap_iff.mpr hij) (swap_isSwap_iff.mpr hjk)⟩
  have hs : (a : Perm α).support = {i,j,k} :=
    support_swap_mul_swap (x := i) (y := j) (z := k) (by simp [hij,hik,hjk])
  have hfix : g * (a : Perm α) * g⁻¹ = a := by rw [(h a).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hm : g i ∈ (a : Perm α).support.map g.toEmbedding :=
    Finset.mem_map.mpr ⟨i,by rw [hs]; simp,rfl⟩
  rw [← support_conj, hfix, hs] at hm
  have hgij : g i ≠ j := fun he => hj (by simp [← he])
  have hgik : g i ≠ k := fun he => hk (by simp [← he])
  simp [hgi,hgij,hgik] at hm

/-- The actual conjugation map from the symmetric group into the
automorphism group of its alternating subgroup is faithful. -/
theorem alternating_symmetric_conjugation_injective (hn : 4 ≤ Fintype.card α) :
    Function.Injective (MulAut.conjNormal : Perm α →* MulAut (alternatingGroup α)) :=
  conjNormal_injective _ (alternating_centralizer_in_symmetric_trivial hn)

#print axioms alternating_symmetric_conjugation_injective

end HS.AlmostSimple
