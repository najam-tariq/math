module

public import Witness.ProjectiveRankTwoBorel
public import Witness.ProjectiveRankTwoOuter
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

/-- A proper subgroup index is strictly greater than (q−1)/gcd(2,q−1).
Use the exact Borel constraints when both the index and the subgroup
order are divisible by the characteristic. -/
theorem pslTwo_index_lower_scaled (hK : Nat.card K = p^f)
    (H : Subgroup (PSL(2,K))) (hH : H ≠ ⊤) :
    Nat.card K-1 < (2:ℕ).gcd (Nat.card K-1)*H.index := by
  let q := Nat.card K
  let d := (2:ℕ).gcd (q-1)
  change q-1 < d*H.index
  have hq : 1 < q := Finite.one_lt_card
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide : 0<2)
  have hGe (hi : q ≤ H.index) : q-1 < d*H.index := by
    have hh : H.index ≤ d*H.index := by
      simpa only [one_mul] using Nat.mul_le_mul_right H.index (show 1 ≤ d by omega)
    exact (show q-1 < q by omega).trans_le (hi.trans hh)
  by_cases hi : p ∣ H.index
  · let U := projectiveUpperRoot K
    have hU : q*U.index = Nat.card (PSL(2,K)) :=
      (congrArg (·*U.index) (projectiveUpperRoot_card (K:=K)).symm).trans U.card_mul_index
    have hUi : ¬p ∣ U.index := (projectiveUpperSylow (K:=K) p).not_dvd_index
    have Hprod := H.card_mul_index
    by_cases hh : p ∣ Nat.card H
    · obtain ⟨s,k,t,hs,hsq,hkd,hks,ht,hHsize⟩ := subgroup_order_constraints (p:=p) H hh
      have hsne : s ≠ q := by
        intro hEq
        have hDiv : s ∣ Nat.card H := ⟨k*t,by rw [hHsize,mul_assoc]⟩
        have hMul := Nat.mul_dvd_mul hDiv hi
        rw [Hprod,← hU,hEq] at hMul
        exact hUi (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q) hMul)
      have hp : Nat.Prime p := Fact.out
      have hsq' : s ∣ p^f := hK ▸ hsq
      obtain ⟨j,hj,hsj⟩ := (Nat.dvd_prime_pow hp).mp hsq'
      have hjf : j < f := lt_of_le_of_ne hj (fun he => hsne (hsj.trans (he ▸ hK.symm)))
      have hgcd : f.gcd j ≤ f-j :=
        Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_left f j) (Nat.gcd_dvd_right f j))
      have hkLe : k ≤ p^(f-j)-1 := by
        have hdm := Nat.dvd_gcd hkd hks
        have hge : 0 < (q-1).gcd (s-1) := Nat.gcd_pos_of_pos_left _ (by omega)
        have he := Nat.le_of_dvd hge hdm
        change k ≤ (Nat.card K-1).gcd (s-1) at he
        rw [hK,hsj,Nat.pow_sub_one_gcd_pow_sub_one] at he
        exact he.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.pos hgcd) 1)
      have hsk : s*k < q := by
        calc
          _ ≤ s*(p^(f-j)-1) := Nat.mul_le_mul_left _ hkLe
          _ < s*p^(f-j) := Nat.mul_lt_mul_of_pos_left (by have := pow_pos hp.pos (f-j); omega) (by omega)
          _ = _ := by
            change s*p^(f-j) = Nat.card K
            rw [hsj,hK,← pow_add,Nat.add_sub_of_le hj]
      have hBig : Nat.card H < q*(q+1) := by
        rw [hHsize]
        exact (Nat.mul_le_mul_left _ ht).trans_lt (Nat.mul_lt_mul_of_pos_right hsk (by omega))
      have hTotal := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2,K)))
      rw [specialLinearTwo_card,specialLinearTwo_center_card_gcd hK] at hTotal
      change q*(q^2-1) = Nat.card (PSL(2,K))*d at hTotal
      rw [← Hprod,mul_assoc] at hTotal
      by_contra! hNo
      have hbad : Nat.card H*(H.index*d) < q*(q^2-1) := by
        calc
          _ ≤ Nat.card H*(q-1) := Nat.mul_le_mul_left _ (by simpa [mul_comm] using hNo)
          _ < (q*(q+1))*(q-1) := Nat.mul_lt_mul_of_pos_right hBig (by omega)
          _ = _ := by
            have hmul : (q+1)*(q-1)=q^2-1 := by
              rw [Nat.mul_comm (q+1),Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
              omega
            rw [mul_assoc,hmul]
      exact (ne_of_lt hbad) hTotal.symm
    · have h := (Fact.out : Nat.Prime p).coprime_pow_of_not_dvd (m:=f) hh
      have hc : Nat.Coprime (Nat.card H) q := by simpa [q,hK] using h
      have hQ : q ∣ H.index := hc.symm.dvd_of_dvd_mul_left (by
        rw [Hprod,← hU]
        exact dvd_mul_right _ _)
      exact hGe (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hQ)
  · exact hGe (le_trans (by omega) (index_ge_projective_line_of_coprime H hH hi))

/-- In all characteristics the index is at least half the field order. -/
theorem pslTwo_index_half_le (hK : Nat.card K = p^f)
    (H : Subgroup (PSL(2,K))) (hH : H ≠ ⊤) : Nat.card K ≤ 2*H.index := by
  have h := pslTwo_index_lower_scaled hK H hH
  have hd := Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_left 2 (Nat.card K-1))
  have hle := Nat.mul_le_mul_right H.index hd
  omega

omit [Fact p.Prime] [CharP K p] in
/-- In characteristic two the same argument gives the full field-order
lower bound, without a classification of maximal subgroups. -/
theorem pslTwo_index_ge_char_two [CharP K 2] (hK : Nat.card K = 2^f)
    (H : Subgroup (PSL(2,K))) (hH : H ≠ ⊤) : Nat.card K ≤ H.index := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hf : f ≠ 0 := by
    intro hh
    simp [hh] at hK
    omega
  have he : 2 ∣ Nat.card K := by
    rw [hK]
    exact dvd_pow_self 2 hf
  have hOdd : ¬ 2 ∣ Nat.card K-1 := by
    intro hh
    have htwo := Nat.dvd_sub he hh
    have hId : Nat.card K-(Nat.card K-1)=1 := by omega
    rw [hId] at htwo
    omega
  have hGcd : (2:ℕ).gcd (Nat.card K-1) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 (Nat.card K-1)) with he | he
    · exact he
    · exact (hOdd (he ▸ Nat.gcd_dvd_right 2 (Nat.card K-1))).elim
  have h := pslTwo_index_lower_scaled hK H hH
  rw [hGcd,one_mul] at h
  omega

#print axioms pslTwo_index_lower_scaled
#print axioms pslTwo_index_half_le
#print axioms pslTwo_index_ge_char_two

end HS.AlmostSimple.RankTwo
