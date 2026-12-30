module

public import Witness.ProjectiveThreeFourRepetition

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple

private theorem cosetIndexRepetition_order_ten {G : Type} [Group G] [Finite G]
    (hG : Nat.card G=10) : CosetIndexRepetition G := by
  classical
  letI := Fintype.ofFinite G
  intro n hn H g hp
  by_contra! h
  have hi : Function.Injective (fun i => (H i).index) := by
    intro i j hj
    by_contra hij
    exact h i j hij hj
  have horders : Function.Injective (fun i => Nat.card (H i)) := by
    intro i j hij
    apply hi
    change Nat.card (H i)=Nat.card (H j) at hij
    have he := (H i).index_mul_card.trans (H j).index_mul_card.symm
    rw [hij] at he
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he
  have ht (i : Fin n) : H i≠⊤ := by
    intro hh
    letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨k,_,hk⟩ := hp (g j)
    have hx : (g i)⁻¹*g j∈H i := hh ▸ Subgroup.mem_top _
    have hy : (g j)⁻¹*g j∈H j := by rw [inv_mul_cancel]; exact (H j).one_mem
    exact hj ((hk j hy).trans (hk i hx).symm)
  let A : Finset ℕ := Finset.univ.image (fun i : Fin n => Nat.card (H i))
  have hsub : A⊆({1,2,5}:Finset ℕ) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hd : Nat.card (H i)∈(10:ℕ).divisors := by
      rw [←hG]
      exact Nat.mem_divisors.mpr ⟨(H i).card_subgroup_dvd_card,Nat.card_pos.ne'⟩
    rw [show (10:ℕ).divisors = {1,2,5,10} by decide] at hd
    rcases Finset.mem_insert.mp hd with hx | hx
    · rw [hx]
      decide
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      decide
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      decide
    have h10 := Finset.mem_singleton.mp hx
    have hcard := (H i).index_mul_card
    rw [h10,hG] at hcard
    exact (ht i (Subgroup.index_eq_one.mp (by omega))).elim
  have hs : ∑ a ∈ A,a = 10 := by
    unfold A
    rw [Finset.sum_image horders.injOn,sum_card_parts H g hp,hG]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=id) (fun a _ _ => Nat.zero_le a)
  change (∑ a ∈ A,a) ≤ ∑ a ∈ ({1,2,5}:Finset ℕ),a at hh
  have h8 : ∑ a ∈ ({1,2,5}:Finset ℕ), a = 8 := by decide
  rw [hs,h8] at hh
  omega

theorem cosetIndexRepetition_card_le_twelve {G : Type} [Group G] [Finite G]
    (h : Nat.card G≤12) : CosetIndexRepetition G := by
  have hPos : 0<Nat.card G := Nat.card_pos
  have hCase (t : ℕ) (hp : 0<t) (ht : t≤12) :
      t∣12 ∨ t=5 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 := by
    interval_cases t <;> decide
  rcases hCase _ hPos h with hD|h5|h7|h8|h9|h10|h11
  · exact cosetIndexRepetition_of_card_dvd_twelve hD
  · exact prime_power_cosetIndexRepetition (k:=1) (by decide : Nat.Prime 5) (by simpa using h5)
  · exact prime_power_cosetIndexRepetition (k:=1) (by decide : Nat.Prime 7) (by simpa using h7)
  · exact prime_power_cosetIndexRepetition (k:=3) Nat.prime_two (by simpa using h8)
  · exact prime_power_cosetIndexRepetition (k:=2) Nat.prime_three (by simpa using h9)
  · exact cosetIndexRepetition_order_ten h10
  · exact prime_power_cosetIndexRepetition (k:=1) (by decide : Nat.Prime 11) (by simpa using h11)

theorem quotientMassBound_le_of_le_twelve {t : ℕ} (h : t≤12) :
    quotientMassBound t≤8/3 := by
  interval_cases t <;> decide +kernel

namespace PSL34

theorem extension_of_small_quotient {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* Projective3)
    (hOut : Nat.card (G ⧸ N)≤12) : CosetIndexRepetition G := by
  have hs : Nat.card N=20160 := (Nat.card_congr e.toEquiv).trans group_card
  have hAllowed (H : Subgroup N) (hH : H ≠ ⊤) : Nat.card H ∈ allowed := by
    rw [←Subgroup.card_map_of_injective (K:=H) (f:=e.toMonoidHom) e.injective]
    apply proper_order_mem
    intro hh
    have he := H.index_map_equiv e
    exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
  have hMass := kernelMass_le_order_sum (X:=N) allowed hAllowed
  have hSum : ∑ d ∈ allowed, d=5033 := by decide +kernel
  rw [hs,←Nat.cast_sum,hSum] at hMass
  have hBound := quotientMassBound_le_of_le_twelve hOut
  have hQ := cosetIndexRepetition_card_le_twelve hOut
  apply normal_extension N (t := Nat.card (G ⧸ N)) Nat.card_pos.ne' (dvd_refl _) hQ
  exact ((mul_le_mul_of_nonneg_left hBound (kernelMass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right hMass (by norm_num))).trans_lt (by norm_num)

#print axioms cosetIndexRepetition_card_le_twelve
#print axioms extension_of_small_quotient

end PSL34
end HS.AlmostSimple
