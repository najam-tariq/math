module

public import Witness.AlternatingOrderEnvelope
public import Witness.AlternatingDivisorRating

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm
open scoped BigOperators

private theorem choose_two_bound {n : ℕ} (hn : 63 ≤ n) :
    n^2 ≤ 3*n.choose 2 := by
  have he : n.choose 2*2 = n*(n-1) := by
    rw [Nat.choose_succ_right_eq n 1,Nat.choose_one_right]
  have h : n*(2*n) ≤ n*(3*(n-1)) := Nat.mul_le_mul_left _ (by omega)
  have hl : n*(2*n) = 2*n^2 := by ring
  have hr : n*(3*(n-1)) = 6*n.choose 2 := by
    rw [show n*(3*(n-1)) = 3*(n*(n-1)) by ring,← he]
    ring
  rw [hl,hr] at h
  omega

private theorem choose_three_bound {n : ℕ} (hn : 63 ≤ n) :
    n^2 ≤ n.choose 3 := by
  have h₂ : n.choose 2*2 = n*(n-1) := by
    rw [Nat.choose_succ_right_eq n 1,Nat.choose_one_right]
  have h₃ : n.choose 3*3 = n.choose 2*(n-2) := Nat.choose_succ_right_eq n 2
  have he : 6*n.choose 3 = n*(n-1)*(n-2) := calc
    _ = 2*(n.choose 3*3) := by ring
    _ = (n.choose 2*2)*(n-2) := by rw [h₃]; ring
    _ = _ := by rw [h₂]
  have h : (6*n)*(n) ≤ ((n-2)*(n-1))*n :=
    Nat.mul_le_mul_right _ (calc
      6*n ≤ 6*(2*(n-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 12*(n-1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega))
  have hl : 6*n*n = 6*n^2 := by ring
  have hr : (n-2)*(n-1)*n = 6*n.choose 3 := by rw [he]; ring
  rw [hl,hr] at h
  omega

private theorem choose_four_le_of_le_half {n k : ℕ} (hk : 4 ≤ k) (hh : k ≤ n/2) :
    n.choose 4 ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private def setStabilizerWeight (n k : ℕ) : ℕ :=
  3 + (if k = 1 then n^2 else 0) + (if k = 2 then 3*n else 0) + (if k = 3 then n else 0)

private theorem setStabilizerWeight_bound {n k : ℕ} (hn : 63 ≤ n) (hk : k ∈ alternatingSetSizes n) :
    n^3*alternatingSetStabilizerOrder n k ≤ setStabilizerWeight n k*finiteAlternatingOrder n := by
  have hk' := Finset.mem_Icc.mp hk
  have he := alternatingSetStabilizerOrder_mul_choose (by omega : 4 ≤ n) (by omega : 2*k ≤ n)
  rw [← he, ← mul_assoc]
  apply Nat.mul_le_mul_right
  by_cases h : k ≤ 3
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · rw [show setStabilizerWeight n 1 = 3+n^2 by simp [setStabilizerWeight],Nat.choose_one_right]
      calc
        _ = n^2*n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have h₂ := Nat.mul_le_mul_left n (choose_two_bound hn)
      rw [show setStabilizerWeight n 2 = 3+3*n by simp [setStabilizerWeight]]
      calc
        _ ≤ (n*(3*n.choose 2)) := by simpa only [pow_succ'] using h₂
        _ = (3*n)*n.choose 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have h₃ := Nat.mul_le_mul_left n (choose_three_bound hn)
      rw [show setStabilizerWeight n 3 = 3+n by simp [setStabilizerWeight]]
      calc
        _ ≤ n*n.choose 3 := by simpa only [pow_succ'] using h₃
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hh : n.choose 4 ≤ n.choose k := choose_four_le_of_le_half (by omega) hk'.2
    have hb := choose_four_cubic_bound (n := n) (by omega)
    rw [setStabilizerWeight,if_neg (by omega),if_neg (by omega),if_neg (by omega),add_zero,add_zero,add_zero]
    exact hb.le.trans (Nat.mul_le_mul_left _ hh)

private theorem blockStabilizerWeight_bound {n a : ℕ} (hn : 63 ≤ n)
    (ha : a ∈ alternatingBlockSizes n) :
    n^3*alternatingEqualBlockOrder a (n/a) ≤ 3*finiteAlternatingOrder n := by
  obtain ⟨haint,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha₂,haₙ⟩ := Finset.mem_Icc.mp haint
  let b := n/a
  have hab : a*b = n := Nat.mul_div_cancel' hd
  have hb : 2 ≤ b := by
    by_contra! h
    have h' := (Nat.mul_le_mul_left a (show b ≤ 1 by omega))
    rw [hab,mul_one] at h'
    omega
  have hc := imprimitive_cubic_factorial_bound a b ha₂ hb (hab.symm ▸ (by omega : 19 ≤ n))
  rw [hab] at hc
  have hp : 2*alternatingEqualBlockOrder a b ≤ a.factorial^b*b.factorial := by
    unfold alternatingEqualBlockOrder
    omega
  have hn' : 2*finiteAlternatingOrder n = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by decide) (by omega : 2 ≤ n))
  have hnum := Nat.mul_le_mul_left (n^3) hp
  have hl : n^3*(2*alternatingEqualBlockOrder a b) = 2*(n^3*alternatingEqualBlockOrder a b) := by ring
  rw [hl,mul_comm (n^3) (a.factorial^b*b.factorial)] at hnum
  change n^3*alternatingEqualBlockOrder a b ≤ _
  omega

private theorem alternatingSetSizes_card_le (n : ℕ) : (alternatingSetSizes n).card ≤ n/2 := by
  rw [alternatingSetSizes,Nat.card_Icc]
  omega

private theorem alternatingBlockSizes_card_le (n : ℕ) : (alternatingBlockSizes n).card ≤ n/2 := by
  unfold alternatingBlockSizes
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

private theorem sum_setStabilizerWeight (n : ℕ) :
    (∑ k ∈ alternatingSetSizes n, setStabilizerWeight n k) ≤
      3*(alternatingSetSizes n).card+n^2+4*n := by
  have hconst : (∑ _ ∈ alternatingSetSizes n, (3:ℕ)) = 3*(alternatingSetSizes n).card :=
    (Finset.sum_const_nat (fun _ _ => rfl)).trans (Nat.mul_comm _ _)
  simp only [setStabilizerWeight,Finset.sum_add_distrib,hconst,Finset.sum_ite_eq']
  split_ifs <;> omega

private theorem sum_nonprimitive_orders {n : ℕ} (hn : 63 ≤ n) :
    n^2*((∑ k ∈ alternatingSetSizes n, alternatingSetStabilizerOrder n k) +
      ∑ a ∈ alternatingBlockSizes n, alternatingEqualBlockOrder a (n/a)) ≤
      (n+7)*finiteAlternatingOrder n := by
  let S := ∑ k ∈ alternatingSetSizes n, alternatingSetStabilizerOrder n k
  let B := ∑ a ∈ alternatingBlockSizes n, alternatingEqualBlockOrder a (n/a)
  let M := finiteAlternatingOrder n
  have hs : n^3*S ≤ (3*(alternatingSetSizes n).card+n^2+4*n)*M := by
    calc
      _ = ∑ k ∈ alternatingSetSizes n, n^3*alternatingSetStabilizerOrder n k := by
        change n^3*(∑ k ∈ alternatingSetSizes n, alternatingSetStabilizerOrder n k) = _
        rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ alternatingSetSizes n, setStabilizerWeight n k*M :=
        Finset.sum_le_sum (fun k hk => setStabilizerWeight_bound hn hk)
      _ = (∑ k ∈ alternatingSetSizes n, setStabilizerWeight n k)*M := by rw [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (sum_setStabilizerWeight n)
  have hb : n^3*B ≤ 3*(alternatingBlockSizes n).card*M := by
    calc
      _ = ∑ a ∈ alternatingBlockSizes n, n^3*alternatingEqualBlockOrder a (n/a) := by
        change n^3*(∑ a ∈ alternatingBlockSizes n, alternatingEqualBlockOrder a (n/a)) = _
        rw [Finset.mul_sum]
      _ ≤ ∑ _ ∈ alternatingBlockSizes n, 3*M :=
        Finset.sum_le_sum (fun a ha => blockStabilizerWeight_bound hn ha)
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl)]; ring
  have hc : (alternatingSetSizes n).card + (alternatingBlockSizes n).card ≤ n := by
    have hs₀ := alternatingSetSizes_card_le n
    have hb₀ := alternatingBlockSizes_card_le n
    omega
  change n^2*(S+B) ≤ (n+7)*M
  apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
  calc
    _ = n^3*S+n^3*B := by ring
    _ ≤ (3*(alternatingSetSizes n).card+n^2+4*n)*M+3*(alternatingBlockSizes n).card*M :=
      Nat.add_le_add hs hb
    _ = (n^2+4*n+3*((alternatingSetSizes n).card+(alternatingBlockSizes n).card))*M := by ring
    _ ≤ (n^2+4*n+3*n)*M :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
    _ = _ := by ring

private theorem setOrder_dvd_factorial {n k : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n) :
    alternatingSetStabilizerOrder n k ∣ n.factorial := by
  have h2 : 2 ∣ k.factorial*(n-k).factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega : 2 ≤ n-k)) _
  exact (Nat.div_dvd_of_dvd h2).trans (Nat.factorial_mul_factorial_dvd_factorial (by omega))

private theorem blockOrder_dvd_factorial {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    alternatingEqualBlockOrder a b ∣ (a*b).factorial := by
  letI : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  letI : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  let K := productBlockStabilizer (Fin b) (Fin a)
  let E := (alternatingGroup (Fin b × Fin a)).subgroupOf K
  have h := E.card_subgroup_dvd_card.trans K.card_subgroup_dvd_card
  rw [show Nat.card E = alternatingEqualBlockOrder a b by
    rw [productBlockStabilizer_even_card,Nat.card_fin,Nat.card_fin]; rfl,
    Nat.card_perm,Nat.card_prod,Nat.card_fin,Nat.card_fin,mul_comm b a] at h
  exact h

/-- The nonprimitive order contribution, including point stabilizers,
is strictly less than 7/12 of the alternating group order in the large
range. This bound does not require induction through point stabilizers. -/
theorem alternating_large_nonprimitive_order_sum (n : ℕ) (hn : 63 ≤ n) :
    12*((∑ k ∈ alternatingSetSizes n, (alternatingSetStabilizerOrder n k).divisors.sum id) +
      ∑ a ∈ alternatingBlockSizes n, (alternatingEqualBlockOrder a (n/a)).divisors.sum id) <
      7*finiteAlternatingOrder n := by
  let S := ∑ k ∈ alternatingSetSizes n, alternatingSetStabilizerOrder n k
  let B := ∑ a ∈ alternatingBlockSizes n, alternatingEqualBlockOrder a (n/a)
  let D := ∑ k ∈ alternatingSetSizes n, (alternatingSetStabilizerOrder n k).divisors.sum id
  let E := ∑ a ∈ alternatingBlockSizes n, (alternatingEqualBlockOrder a (n/a)).divisors.sum id
  let M := finiteAlternatingOrder n
  have hS : 2*D ≤ n*S := by
    change 2*(∑ k ∈ alternatingSetSizes n, (alternatingSetStabilizerOrder n k).divisors.sum id) ≤
      n*(∑ k ∈ alternatingSetSizes n, alternatingSetStabilizerOrder n k)
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk₂ : 2*k ≤ n := by
      have h := (Finset.mem_Icc.mp hk).2
      omega
    exact alternating_divisor_sum_bound_of_dvd_factorial (by omega)
      (alternatingSetStabilizerOrder_pos (by omega) hk₂).ne' (setOrder_dvd_factorial (by omega) hk₂)
  have hB : 2*E ≤ n*B := by
    change 2*(∑ a ∈ alternatingBlockSizes n, (alternatingEqualBlockOrder a (n/a)).divisors.sum id) ≤
      n*(∑ a ∈ alternatingBlockSizes n, alternatingEqualBlockOrder a (n/a))
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨hai,hd⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₂,haₙ⟩ := Finset.mem_Icc.mp hai
    have hab : a*(n/a) = n := Nat.mul_div_cancel' hd
    have hb : 2 ≤ n/a := by
      by_contra! h
      have h' := Nat.mul_le_mul_left a (show n/a ≤ 1 by omega)
      rw [hab,mul_one] at h'
      omega
    have hfact := blockOrder_dvd_factorial ha₂ hb
    rw [hab] at hfact
    exact alternating_divisor_sum_bound_of_dvd_factorial (by omega)
      (alternatingEqualBlockOrder_pos ha₂ hb).ne' hfact
  have hm : 0 < M := Nat.div_pos (Nat.factorial_le (by omega : 2 ≤ n)) (by decide)
  have h : n*(12*(D+E)) < n*(7*M) := calc
    _ = 6*(n*(2*D+2*E)) := by ring
    _ ≤ 6*(n*(n*S+n*B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hS hB))
    _ = 6*(n^2*(S+B)) := by ring
    _ ≤ 6*((n+7)*M) := Nat.mul_le_mul_left _ (sum_nonprimitive_orders hn)
    _ = (6*(n+7))*M := by ring
    _ < (n*7)*M := Nat.mul_lt_mul_of_pos_right (by omega) hm
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left h

#print axioms alternating_large_nonprimitive_order_sum

end HS.AlmostSimple
