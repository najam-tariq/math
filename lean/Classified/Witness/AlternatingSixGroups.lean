module

public import Witness.AlternatingSixSimple
public import Witness.AlternatingSixSylow
public import Witness.TableData
public import Witness.SimpleCosetIndex

@[expose] public section

open Equiv

namespace HS.AlmostSimple

private theorem sylow_index_eq {G : Type} [Group G] [Finite G] {p m i : ℕ}
    (P : Sylow p G) (hG : Nat.card G = i*m) (hP : Nat.card P = m) (hm : 0 < m) :
    (P : Subgroup G).index = i := by
  have h := (P : Subgroup G).index_mul_card
  change (P : Subgroup G).index * Nat.card P = Nat.card G at h
  rw [hP,hG] at h
  exact Nat.eq_of_mul_eq_mul_right hm h

private theorem five_count_options {n j : ℕ}
    (hn : n = 15 ∨ n = 20 ∨ n = 30 ∨ n = 40 ∨ n = 45)
    (hd : j ∣ n/5) (hm : j ≡ 1 [MOD 5]) : j = 1 ∨ n = 30 ∧ j = 6 := by
  have hb : j ≤ 9 := (Nat.le_of_dvd (by omega : 0 < n/5) hd).trans (by omega)
  rcases hn with rfl|rfl|rfl|rfl|rfl <;>
    interval_cases j <;> norm_num [Nat.ModEq] at *

private theorem three_count_options {j : ℕ} (hd : j ∣ 10)
    (hm : j ≡ 1 [MOD 3]) : j = 1 ∨ j = 10 := by
  have hb : j ≤ 10 := Nat.le_of_dvd (by decide) hd
  interval_cases j <;> norm_num [Nat.ModEq] at *

/-- The five unwanted orders below 60 are impossible for a group of even
permutations of six letters. -/
theorem a6_forbidden_orders {G : Type} [Group G] [Finite G]
    (f : G →* Perm (Fin 6)) (hf : Function.Injective f)
    (he : ∀ x : G, Perm.sign (f x) = 1)
    (hG : Nat.card G = 15 ∨ Nat.card G = 20 ∨ Nat.card G = 30 ∨
      Nat.card G = 40 ∨ Nat.card G = 45) : False := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp (P : Sylow 5 G) : Nat.card P = 5 := by
    rw [P.card_eq_multiplicity]
    rcases hG with h|h|h|h|h <;> rw [h] <;> decide +kernel
  let P : Sylow 5 G := default
  have hi : (P : Subgroup G).index = Nat.card G/5 :=
    sylow_index_eq P (by omega) (hp P) (by decide)
  have hd := P.card_dvd_index
  rw [hi] at hd
  rcases five_count_options hG hd (card_sylow_modEq_one 5 G) with h5 | ⟨h30,h5⟩
  · letI : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp h5).1
    letI := P.normal_of_subsingleton
    have hh := card_le_ten_of_normal_five f hf he (P : Subgroup G) (hp P)
    omega
  · have hq (Q : Sylow 3 G) : Nat.card Q = 3 := by
      rw [Q.card_eq_multiplicity,h30]
      decide +kernel
    let Q : Sylow 3 G := default
    have hI : (Q : Subgroup G).index = 10 := sylow_index_eq Q h30 (hq Q) (by decide)
    have hd := Q.card_dvd_index
    rw [hI] at hd
    rcases three_count_options hd (card_sylow_modEq_one 3 G) with h3 | h3
    · letI : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h3).1
      letI := Q.normal_of_subsingleton
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [hq Q])
      obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (h30 ▸ (by decide : 5 ∣ 30))
      have hx' : orderOf (x:G)=3 :=
        (orderOf_injective (Q : Subgroup G).subtype Subtype.coe_injective x).trans hx
      have hc := commute_of_normal_three (Q : Subgroup G) (hq Q) g hg x
      have h15 := hc.orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [hg,hx']; decide)
      rw [hg,hx'] at h15
      exact no_order_fifteen (f (g*(x:G))) ((orderOf_injective f hf _).trans h15)
    · have hh := two_sylow_card_bound (p := 5) (q := 3) (by decide) hp hq
      rw [h5,h3,h30] at hh
      norm_num at hh

/-- The coset action of a proper subgroup in a simple group of order 360 is
faithful, so it cannot have degree at most five. -/
theorem index_ge_six_of_simple_card_360 {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 360) (H : Subgroup G) (hH : H ≠ ⊤) :
    6 ≤ H.index := by
  have hCard := card_le_index_factorial_of_simple H hH
  rw [hG] at hCard
  by_contra! h
  have hLe := Nat.factorial_le (show H.index ≤ 5 by omega)
  norm_num at hLe
  omega

theorem alternatingSix_order_cover {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 360) (f : G →* Perm (Fin 6)) (hf : Function.Injective f)
    (he : ∀ x : G, Perm.sign (f x) = 1)
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H ∈ alternatingSixProperOrders := by
  have h₁ := index_ge_six_of_simple_card_360 hG H hH
  have h₂ := H.card_mul_index
  rw [hG] at h₂
  have hs : Nat.card H ≤ 60 := by
    have h := Nat.mul_le_mul_left (Nat.card H) h₁
    omega
  have hdvd := H.card_subgroup_dvd_card
  rw [hG] at hdvd
  have hcert : ((360:ℕ).divisors.filter (· ≤ 60)) =
      alternatingSixProperOrders ∪ {15,20,30,40,45} := by decide +kernel
  have hmem : Nat.card H ∈ (360:ℕ).divisors.filter (· ≤ 60) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd,by decide⟩, hs⟩
  rw [hcert, Finset.mem_union] at hmem
  rcases hmem with h | h
  · exact h
  · rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,
      Finset.mem_singleton] at h
    exact (a6_forbidden_orders (f.comp H.subtype) (hf.comp Subtype.coe_injective)
      (fun x => he x) h).elim

theorem alternatingSix_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (e : N ≃* alternatingGroup (Fin 6)) (hOut : Nat.card (G ⧸ N) ∣ 4) :
    CosetIndexRepetition G := by
  letI : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingSix_isSimpleGroup
  letI : IsSimpleGroup N := e.isSimpleGroup
  have hN : Nat.card N = 360 := (Nat.card_congr e.toEquiv).trans alternatingSix_card_actual
  exact alternatingSix_two_power_extension N hN
    (alternatingSix_order_cover hN ((alternatingGroup (Fin 6)).subtype.comp e.toMonoidHom)
      (Subtype.coe_injective.comp e.injective)
      (fun x => Perm.mem_alternatingGroup.mp (e x).property)) hOut

#print axioms a6_forbidden_orders
#print axioms index_ge_six_of_simple_card_360
#print axioms alternatingSix_order_cover
#print axioms alternatingSix_extension_of_identification

end HS.AlmostSimple
