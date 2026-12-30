module

public import Witness.DivisorCountCube
public import Witness.TableCertificate

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple

/-- Proper subgroup orders allowed by divisibility and index at least p
in an ambient group of order p*m. -/
def primeMultipleOrders (p m : ℕ) : Finset ℕ :=
  (p*m).divisors.filter (· ≤ m)

private theorem order_sum_le_of_prime_multiple {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (primeMultipleOrders p m).sum id ≤ m.divisors.sum id + m.divisors.card*m := by
  let D := m.divisors
  let B := D.filter (fun a => p*a ≤ m)
  let A := B.image (p*·)
  have hsub : primeMultipleOrders p m ⊆ D ∪ A := by
    intro d hd
    obtain ⟨hd,hle⟩ := Finset.mem_filter.mp hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    have hvD : v ∈ D := Nat.mem_divisors.mpr ⟨hv,hm.ne'⟩
    rcases (Nat.dvd_prime hp).mp hu with rfl | rfl
    · rw [he,one_mul]
      exact Finset.mem_union_left _ hvD
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨hvD,he ▸ hle⟩,he.symm⟩)
  have hB : (∑ a ∈ B, p*a) ≤ D.card*m := by
    calc
      _ ≤ ∑ _ ∈ B, m := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
      _ = B.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  calc
    _ ≤ (D ∪ A).sum id := Finset.sum_le_sum_of_subset hsub
    _ ≤ D.sum id + A.sum id := by
      have h := Finset.sum_union_inter (s₁:=D) (s₂:=A) (f:=id)
      change (D ∪ A).sum id + (D ∩ A).sum id = D.sum id + A.sum id at h
      omega
    _ ≤ D.sum id + (∑ a ∈ B, p*a) :=
      Nat.add_le_add_left (sum_image_id_le B (p*·)) _
    _ ≤ _ := Nat.add_le_add_left hB _

set_option maxHeartbeats 3000000 in
private theorem divisor_reciprocal_le (m : ℕ) :
    (∑ d ∈ m.divisors, (1:ℚ)/d) ≤ 4 + (m.divisors.card:ℚ)/16 := by
  let D := m.divisors
  let B := D.filter (· < 16)
  have hSmall : B ⊆ Finset.Icc 1 15 := by
    intro d hd
    obtain ⟨hd,hlt⟩ := Finset.mem_filter.mp hd
    have hM := Nat.mem_divisors.mp hd
    have hpos := Nat.pos_of_dvd_of_pos hM.1 (Nat.pos_of_ne_zero hM.2)
    exact Finset.mem_Icc.mpr ⟨hpos,by omega⟩
  have h4 : (∑ d ∈ Finset.Icc (1:ℕ) 15, (1:ℚ)/d) ≤ 4 := by decide +kernel
  have hS : (∑ d ∈ B, (1:ℚ)/d) ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSmall (fun _ _ _ => by positivity)).trans h4
  have hpoint (d : ℕ) : (1:ℚ)/d ≤ (if d < 16 then (1:ℚ)/d else 0) + 1/16 := by
    split_ifs with h
    · exact le_add_of_nonneg_right (by norm_num)
    · have h16 : (16:ℚ) ≤ d := by exact_mod_cast (show 16 ≤ d by omega)
      simpa using div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by norm_num) (by norm_num) h16
  calc
    _ ≤ ∑ d ∈ D, ((if d < 16 then (1:ℚ)/d else 0) + 1/16) :=
      Finset.sum_le_sum fun d _ => hpoint d
    _ = (∑ d ∈ B, (1:ℚ)/d) + (D.card:ℚ)/16 := by
      have hF : (∑ d ∈ D, (if d < 16 then (1:ℚ)/d else 0)) =
          ∑ d ∈ B, (1:ℚ)/d := (Finset.sum_filter _ _).symm
      rw [Finset.sum_add_distrib,hF,Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := add_le_add hS le_rfl

private theorem divisor_sum_ratio {m : ℕ} (hm : 0 < m) :
    ((m.divisors.sum id:ℕ):ℚ) / m = ∑ d ∈ m.divisors, (1:ℚ)/d := by
  rw [Nat.cast_sum,Finset.sum_div]
  calc
    (∑ d ∈ m.divisors, (id d:ℚ)/m) = ∑ d ∈ m.divisors, ((m/d:ℕ):ℚ)/m :=
      (Nat.sum_div_divisors m (fun d => (d:ℚ)/m)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hD := Nat.dvd_of_mem_divisors hd
      have hp := Nat.pos_of_dvd_of_pos hD hm
      have hmn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hdp : (d:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      apply (div_eq_div_iff hmn hdp).mpr
      rw [one_mul]
      exact_mod_cast Nat.div_mul_cancel hD

private theorem divisor_count_le_prime_ratio {p m : ℕ} (hp : 223 ≤ p) (hm : 2*m ≤ p^2) :
    5*m.divisors.card ≤ 3*p := by
  have h : (5*m.divisors.card)^3 ≤ (3*p)^3 := by
    calc
      _ = 125*m.divisors.card^3 := by ring
      _ ≤ 125*(96*m) := Nat.mul_le_mul_left _ (divisor_count_cube_le m)
      _ = 6000*(2*m) := by ring
      _ ≤ 6000*p^2 := Nat.mul_le_mul_left _ hm
      _ ≤ (27*p)*p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  by_contra! hlt
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0))

set_option maxHeartbeats 1200000 in
/-- For prime p at least 223, the exact divisor envelope below index p
has normalized mass strictly less than 2/3 whenever 2*m ≤ p². -/
theorem large_prime_multiple_score {p m : ℕ} (hPrime : p.Prime) (hp : 223 ≤ p)
    (hm : 0 < m) (hm2 : 2*m ≤ p^2) :
    3*(primeMultipleOrders p m).sum id < 2*(p*m) := by
  let D := m.divisors
  let c := D.card
  have hNat := order_sum_le_of_prime_multiple hPrime hm
  have hE : (((primeMultipleOrders p m).sum id:ℕ):ℚ) ≤ ((D.sum id:ℕ):ℚ) + (c:ℚ)*m := by
    exact_mod_cast hNat
  have hmQ : (0:ℚ) < m := by exact_mod_cast hm
  have hSum : ((D.sum id:ℕ):ℚ) ≤ (m:ℚ)*(4+(c:ℚ)/16) := by
    rw [mul_comm]
    apply (div_le_iff₀ hmQ).mp
    change ((m.divisors.sum id:ℕ):ℚ)/m ≤ _
    rw [divisor_sum_ratio hm]
    exact divisor_reciprocal_le m
  have hC : (5:ℚ)*c ≤ 3*p := by
    exact_mod_cast divisor_count_le_prime_ratio hp hm2
  have hpQ : (223:ℚ) ≤ p := by exact_mod_cast hp
  have hLin : 3*(4+(c:ℚ)/16+c) < 2*p := by linarith
  have hFinal : 3*(((primeMultipleOrders p m).sum id:ℕ):ℚ) < 2*((p:ℚ)*m) := by
    calc
      _ ≤ 3*((m:ℚ)*(4+(c:ℚ)/16)+c*m) :=
        mul_le_mul_of_nonneg_left (hE.trans (add_le_add hSum le_rfl)) (by norm_num)
      _ = (3*(4+(c:ℚ)/16+c))*m := by ring
      _ < (2*p)*m := mul_lt_mul_of_pos_right hLin hmQ
      _ = _ := by ring
  exact_mod_cast hFinal

#print axioms large_prime_multiple_score

end HS.AlmostSimple
