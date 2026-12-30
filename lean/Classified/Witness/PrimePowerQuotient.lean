module

public import Witness.NormalExtension

@[expose] public section

open scoped BigOperators
open Function

namespace HS.AlmostSimple

/-- A finite group of prime-power order satisfies the repetition property.
If the coset sizes were distinct, the unique smallest size would be the
only summand not divisible by the next power of the prime. -/
theorem prime_power_cosetIndexRepetition {G : Type} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hSize : Nat.card G=p^k) :
    CosetIndexRepetition G := by
  classical
  letI := Fintype.ofFinite G
  intro n hn H g hP
  by_contra! hNo
  have hDistinct : Injective (fun i => (H i).index) := by
    intro i j he
    by_contra hne
    exact hNo i j hne he
  have hCard : Injective (fun i => Nat.card (H i)) := by
    intro i j he
    apply hDistinct
    change Nat.card (H i) = Nat.card (H j) at he
    have hi := (H i).index_mul_card
    have hj := (H j).index_mul_card
    rw [he] at hi
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hi.trans hj.symm)
  have he (i : Fin n) : ∃ e ≤ k, Nat.card (H i) = p^e :=
    (Nat.dvd_prime_pow hp).mp (hSize ▸ Subgroup.card_subgroup_dvd_card (H i))
  choose e hek he using he
  have hInjE : Injective e := by
    intro i j h
    apply hCard
    change Nat.card (H i) = Nat.card (H j)
    rw [he i,he j,h]
  let i0 : Fin n := ⟨0,by omega⟩
  let i1 : Fin n := ⟨1,by omega⟩
  have hi01 : i0≠i1 := by intro h; exact zero_ne_one (congrArg Fin.val h)
  let W := (Finset.univ : Finset (Fin n)).image e
  have hW : W.Nonempty := ⟨e i0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem W hW)
  have hMin (j : Fin n) : e i ≤ e j := hi ▸ Finset.min'_le W _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hGt (j : Fin n) (hj : j ≠ i) : e i < e j :=
    lt_of_le_of_ne (hMin j) (fun he => hj ((hInjE he).symm))
  have hiK : e i+1 ≤ k := by
    by_cases h : i=i0
    · exact (hGt i1 (h ▸ hi01.symm)).trans_le (hek i1)
    · exact (hGt i0 (Ne.symm h)).trans_le (hek i0)
  let A := (Finset.univ : Finset (Fin n)).erase i
  have hRest : p^(e i+1) ∣ ∑ j ∈ A, Nat.card (H j) := by
    apply Finset.dvd_sum
    intro j hj
    rw [he j]
    exact pow_dvd_pow p (hGt j (Finset.ne_of_mem_erase hj))
  have hAll : (∑ j ∈ A, Nat.card (H j)) + Nat.card (H i)=p^k := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i),sum_card_parts H g hP,hSize]
  have hPd : p^(e i+1) ∣ (∑ j ∈ A, Nat.card (H j))+Nat.card (H i) :=
    hAll.symm ▸ pow_dvd_pow p hiK
  have hBad : p^(e i+1) ∣ p^(e i) := by
    have h := Nat.dvd_sub hPd hRest
    rwa [Nat.add_sub_cancel_left,he i] at h
  have hLe := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hBad
  omega

theorem cosetIndexRepetition_of_card_dvd_prime_power {G : Type} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (h : Nat.card G ∣ p^k) : CosetIndexRepetition G := by
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp h
  exact prime_power_cosetIndexRepetition hp he

#print axioms prime_power_cosetIndexRepetition
#print axioms cosetIndexRepetition_of_card_dvd_prime_power

end HS.AlmostSimple
