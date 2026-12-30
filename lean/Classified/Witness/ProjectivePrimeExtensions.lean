module

public import Witness.ProjectivePrimeOuter
public import Witness.ProjectiveRankTwoSimple
public import Witness.SimpleOrder168
public import Witness.AlternatingSixOuter
public import Witness.PrimeIndexDivisorMass
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.RankTwo

private def orderPrimePSL (p : ℕ) : ℕ := p*(p^2-1)/2

private def primeOrderEnvelope (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (orderPrimePSL p / p)).filter (· ∣ orderPrimePSL p)

private theorem one_ne_neg_one_of_prime_large {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (1:ZMod p) ≠ -1 := by
  intro h
  have h2 : (2:ZMod p) = 0 := by
    calc
      (2:ZMod p) = 1+1 := one_add_one_eq_two.symm
      _ = -1+1 := congrArg (·+1) h
      _ = 0 := neg_add_cancel _
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)

private theorem pslPrime_card {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Nat.card (PSL(2,ZMod p)) = orderPrimePSL p := by
  rw [projectiveSpecialLinearTwo_card,Nat.card_zmod,if_neg (one_ne_neg_one_of_prime_large hp)]
  rfl

theorem pslPrime_card_dvd {p : ℕ} [Fact p.Prime] :
    p ∣ Nat.card (PSL(2,ZMod p)) := by
  have h := (projectiveUpperRoot (ZMod p)).card_subgroup_dvd_card
  rwa [projectiveUpperRoot_card,Nat.card_zmod] at h

theorem pslPrime_index_ge {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (H : Subgroup (PSL(2,ZMod p))) (hH : H ≠ ⊤) : p ≤ H.index := by
  letI := pslTwo_isSimpleGroup_of_card_gt_three (K:=ZMod p) (by simpa only [Nat.card_zmod] using hp)
  exact (Fact.out : Nat.Prime p).dvd_factorial.mp
    (pslPrime_card_dvd.trans (card_dvd_index_factorial_of_simple H hH))

private theorem pslPrime_extension_of_score {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,ZMod p))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1)
    (hScore : 3 * (∑ x ∈ primeOrderEnvelope p, x) < 2 * orderPrimePSL p) :
    CosetIndexRepetition G := by
  have hCard : Nat.card N = orderPrimePSL p :=
    (Nat.card_congr e.toEquiv).trans (pslPrime_card (by omega))
  have hDiv : p ∣ Nat.card N := (Nat.card_congr e.toEquiv).symm ▸ pslPrime_card_dvd
  have hP : IsSimpleGroup (PSL(2,ZMod p)) :=
    pslTwo_isSimpleGroup_of_card_gt_three (by simpa only [Nat.card_zmod] using hp)
  letI := hP
  letI := e.isSimpleGroup
  have hCover (H : Subgroup N) (hH : H ≠ ⊤) : Nat.card H ∈ primeOrderEnvelope p := by
    have hI := (Fact.out : Nat.Prime p).dvd_factorial.mp
      (hDiv.trans (card_dvd_index_factorial_of_simple H hH))
    have hmul := Nat.mul_le_mul_left (Nat.card H) hI
    rw [H.card_mul_index,hCard] at hmul
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.card_pos,?_⟩,hCard ▸ H.card_subgroup_dvd_card⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hmul
  have hMass := kernelMass_le_order_sum (X:=N) (primeOrderEnvelope p) hCover
  rw [← Nat.cast_sum,hCard] at hMass
  have hOut : Nat.card (G ⧸ N) ∣ 2 :=
    (quotient_card_dvd_outer N hC).trans
      ((Nat.card_congr (outerAutCongr e).toEquiv).symm ▸ pslPrime_outer_card_dvd_two)
  have hQ := cosetIndexRepetition_of_card_dvd_prime_power (G:=G ⧸ N)
    Nat.prime_two (k:=1) (by simpa using hOut)
  apply normal_extension N (t:=2) (by decide) hOut hQ
  have hM : quotientMassBound 2 = 3/2 := by decide +kernel
  rw [hM]
  apply (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt
  have hPos : (0:ℚ) < orderPrimePSL p := by
    rw [← hCard]
    exact_mod_cast (Nat.card_pos : 0 < Nat.card N)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hPos]
  have hRat : (3:ℚ) * (↑(∑ x ∈ primeOrderEnvelope p, x):ℚ) < 2 * ↑(orderPrimePSL p) := by
    exact_mod_cast hScore
  linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem small_prime_scores : ∀ p : Fin 64, 7 ≤ (p:ℕ) → Nat.Prime p →
    3 * (∑ x ∈ primeOrderEnvelope p, x) < 2 * orderPrimePSL p := by
  decide +kernel

/-- For every prime from 7 through 61 the actual projective matrix socle
satisfies the extension conclusion without a cited group bound.
The finite score uses only the divisors below order divided by the prime. -/
theorem pslPrime_small_extension {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (h64 : p < 64)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,ZMod p))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G :=
  pslPrime_extension_of_score (by omega) N e hC (small_prime_scores ⟨p,h64⟩ hp Fact.out)

private theorem prime_envelope_decomposition {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    orderPrimePSL p = p*((p^2-1)/2) ∧
    primeOrderEnvelope p = primeMultipleOrders p ((p^2-1)/2) ∧
    0 < (p^2-1)/2 ∧ 2*((p^2-1)/2) ≤ p^2 := by
  let m := (p^2-1)/2
  have hp' : Nat.Prime p := Fact.out
  have hOdd := (hp'.eq_two_or_odd).resolve_left (by omega)
  have hEven : 2 ∣ p^2-1 := by
    have h := Nat.mod_add_div p 2
    rw [hOdd] at h
    let k := p/2
    have he : p = 2*k+1 := by change p = 2*(p/2)+1; omega
    have hSquare : p^2 = 2*(2*k*(k+1))+1 := by
      calc
        _ = (2*k+1)^2 := congrArg (·^2) he
        _ = _ := by ring
    exact ⟨2*k*(k+1),by omega⟩
  have hOrder : orderPrimePSL p = p*m := by
    unfold orderPrimePSL
    exact Nat.mul_div_assoc p hEven
  have hm : 0 < m := by
    have h2 := Nat.pow_le_pow_left (show 2 ≤ p by omega) 2
    change 0 < (p^2-1)/2
    omega
  have hEven' : m*2 = p^2-1 := Nat.div_mul_cancel hEven
  have hEnv : primeOrderEnvelope p = primeMultipleOrders p m := by
    unfold primeOrderEnvelope primeMultipleOrders
    rw [hOrder,Nat.mul_div_cancel_left _ hp'.pos]
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_,hd⟩,hdvd⟩
      exact ⟨⟨hdvd,mul_ne_zero hp'.ne_zero hm.ne'⟩,hd⟩
    · rintro ⟨⟨hdvd,_⟩,hd⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos hp'.pos hm),hd⟩,hdvd⟩
  exact ⟨hOrder,hEnv,hm,by rw [mul_comm,hEven']; omega⟩

/-- The uniform arithmetic sieve closes every prime-field socle of
characteristic at least 223. No finite field size ceiling is assumed. -/
theorem pslPrime_large_extension {p : ℕ} [Fact p.Prime] (hp : 223 ≤ p)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,ZMod p))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  obtain ⟨ho,hE,hm,hm2⟩ := prime_envelope_decomposition (p:=p) (by omega)
  apply pslPrime_extension_of_score (by omega) N e hC
  rw [ho,hE]
  exact large_prime_multiple_score Fact.out hp hm hm2

#print axioms pslPrime_index_ge
#print axioms pslPrime_small_extension
#print axioms pslPrime_large_extension

end HS.AlmostSimple.RankTwo
