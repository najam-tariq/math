module

public import Witness.SmallQuotients
public import Witness.OrderBounds

@[expose] public section

/-!
For a prime-power quotient the orders of all projections are comparable
under divisibility. Normalize by their actual maximum and count subgroup
orders in the extension just once, even across different projected rows.
-/
namespace HS.AlmostSimple

noncomputable section
open Function

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

section
variable [Fintype G] [DecidableEq G] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
    {n : ℕ} (H : Fin n → Subgroup G) (g : Fin n → G)

theorem split_order_sum (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i) :
    ∑ i ∈ splitIndices N H, Nat.card (H i) = Nat.card N * (uncovered N H g).card := by
  have he : (∑ i ∈ splitIndices N H, (Nat.card (H i):ℚ)) =
      (Nat.card N:ℚ) * (uncovered N H g).card := by
    rw [mass_of_split_parts N H g hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpos : (0:ℚ)<cell N (H i) := by exact_mod_cast cell_pos N (H i)
    rw [← div_eq_mul_one_div, ← mul_div_assoc,eq_div_iff hpos.ne',mul_comm (Nat.card N:ℚ)]
    exact_mod_cast card_mul_cell N (H i)
  exact_mod_cast he
end

theorem dvd_of_le_prime_power {p e a b : ℕ} (hp : Nat.Prime p) (ha : a ∣ p^e)
    (hb : b ∣ p^e) (hle : a ≤ b) : a ∣ b := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)

#print axioms split_order_sum
#print axioms dvd_of_le_prime_power
/-- The sum of all divisors no larger than s/m, with each divisor counted once. -/
def orderTail (s m : ℕ) : ℕ := (s.divisors.filter fun d => d * m ≤ s).sum id

theorem tail_mono_scale {s m k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    orderTail s m * k ≤ orderTail (s*k) m := by
  let a := s.divisors.filter fun d => d * m ≤ s
  let b := (s*k).divisors.filter fun d => d * m ≤ s*k
  have h : a.image (· * k) ⊆ b := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hd,he⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩,?_⟩
    · exact Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) _
    · rw [mul_right_comm]
      exact Nat.mul_le_mul_right k he
  have h' := Finset.sum_le_sum_of_subset h (f:=id)
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hk he)] at h'
  unfold orderTail
  rw [Finset.sum_mul]
  exact h'

theorem tail_lt_of_dvd {s m t : ℕ} (hs : 0 < s) (hd : s ∣ t) (ht : orderTail t m < t) :
    orderTail s m < s := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; simp [he] at ht)
  exact lt_of_mul_lt_mul_right ((tail_mono_scale hs hk).trans_lt ht) (by omega)

/-- The proper subgroup index cutoff controls every row of the lifting argument. -/
theorem cell_cutoff {m : ℕ} (hm : ∀ U : Subgroup N, U ≠ ⊤ → m ≤ U.index)
    (H : Subgroup G) (hH : ¬N ≤ H) : m ≤ cell N H := by
  apply hm (H.subgroupOf N)
  intro h
  apply hH
  apply (cell_eq_one N H).mp
  exact Subgroup.index_eq_one.mpr h

#print axioms tail_lt_of_dvd
#print axioms cell_cutoff

/-- If the quotient is a p-group, an ambient bound on the reciprocal
tail at the full possible extension order suffices. No maximal orders
or bound on the number of subgroup types is needed. -/
theorem extension_distinct_tail {p e m : ℕ} (hp : Nat.Prime p)
    (hq : Nat.card (G ⧸ N) ∣ p^e)
    (hm : ∀ U : Subgroup N, U ≠ ⊤ → m ≤ U.index)
    (ht : orderTail (Nat.card N * p^e) m < Nat.card N * p^e) :
    CosetIndexRepetition G := by
  classical
  haveI := Fintype.ofFinite G
  haveI := Fintype.ofFinite (G ⧸ N)
  intro n hn H g h
  by_cases hw : ∀ i, N ≤ H i
  · exact repeat_if_all_whole N hn H g h (cosetIndexRepetition_of_card_dvd_prime_power hp hq) hw
  by_contra! distinct
  have inj : Injective (fun i => Nat.card (H i)) := by
    intro i j he
    by_contra hne
    have heq := (H i).index_mul_card
    change Nat.card (H i) = Nat.card (H j) at he
    rw [he] at heq
    exact distinct i j hne (Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (heq.trans (H j).index_mul_card.symm))
  obtain ⟨i,hi⟩ := not_forall.mp hw
  let R := splitIndices N H
  have hR : R.Nonempty := ⟨i,(mem_splitIndices N H).mpr hi⟩
  obtain ⟨j,hj,hmax⟩ := R.exists_max_image (fun a => row N (H a)) hR
  let d := row N (H j)
  have hd : 0 < d := row_pos N _
  have hdiv : d ∣ p^e := (row_dvd N _).trans hq
  have hl : d ≤ (uncovered N H g).card := by
    have ht' := Finset.card_le_card (imagePart_subset_uncovered N H g hj h)
    rwa [imagePart_card] at ht'
  have hs : 0 < Nat.card N * d := Nat.mul_pos Nat.card_pos hd
  have hb := tail_lt_of_dvd hs (Nat.mul_dvd_mul_left (Nat.card N) hdiv) ht
  let T := (Nat.card N * d).divisors.filter (fun x => x * m ≤ Nat.card N * d)
  have hsub : R.image (fun i => Nat.card (H i)) ⊆ T := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have hk' : row N (H k) ≤ d := hmax k hk
    have hm' := cell_cutoff N hm (H k) ((mem_splitIndices N H).mp hk)
    have he := (card_mul_cell N (H k)).trans (mul_comm _ _)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hs.ne'⟩,?_⟩
    · exact (dvd_of_mul_right_eq _ he).trans (Nat.mul_dvd_mul_left _
        (dvd_of_le_prime_power hp ((row_dvd N _).trans hq) hdiv hk'))
    · exact (Nat.mul_le_mul_left _ hm').trans (he.le.trans (Nat.mul_le_mul_left _ hk'))
  have hc := Finset.sum_le_sum_of_subset hsub (f:=id)
  rw [Finset.sum_image inj.injOn] at hc
  apply not_lt_of_ge _ hb
  exact (Nat.mul_le_mul_left _ hl).trans ((split_order_sum N H g h).symm.le.trans hc)

#print axioms extension_distinct_tail

end

end HS.AlmostSimple
