module

public import Witness.ProjectiveRankTwoTriples
public import Witness.ProjectivePrimeOuter
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem fieldAut_card_of_card_pow (hK : Nat.card K = p^f) :
    Nat.card (K ≃+* K) = f := by
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := inferInstance
  let e : (K ≃+* K) ≃ (K ≃ₐ[ZMod p] K) :=
    { toFun := fun σ => { σ with
        commutes' := by
          intro x
          obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
          rw [map_intCast (algebraMap (ZMod p) K)]
          exact map_intCast σ k }
      invFun := AlgEquiv.toRingEquiv
      left_inv := fun _ => rfl
      right_inv := fun σ => AlgEquiv.ext fun _ => rfl }
  have hf : Module.finrank (ZMod p) K = f := by
    apply Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt
    have h := Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=K)
    rw [Nat.card_zmod] at h
    exact h.symm.trans hK
  rw [Nat.card_congr e,IsGalois.card_aut_eq_finrank,hf]

local notation "SLcenter" => Subgroup.center (SL(2,K))

theorem specialLinearTwo_center_card_gcd (hK : Nat.card K = p^f) :
    Nat.card SLcenter = (2:ℕ).gcd (Nat.card K-1) := by
  have hp : Nat.Prime p := Fact.out
  have hq : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hf : f ≠ 0 := by
    intro hh
    simp [hh] at hK
    omega
  have hchar : (1:K) = -1 ↔ p = 2 := by
    constructor
    · intro h
      have htwo : (2:K) = 0 := by
        calc
          (2:K) = 1+1 := one_add_one_eq_two.symm
          _ = -1+1 := congrArg (·+1) h
          _ = 0 := neg_add_cancel _
      have hd := (CharP.cast_eq_zero_iff K p 2).mp htwo
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
    · intro h
      have hz : (2:K) = 0 := (CharP.cast_eq_zero_iff K p 2).mpr (by rw [h])
      exact eq_neg_iff_add_eq_zero.mpr (one_add_one_eq_two.trans hz)
  have hEven : 2 ∣ Nat.card K ↔ p = 2 := by
    rw [hK]
    constructor
    · intro h
      have hd := Nat.prime_two.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · exact h.symm
    · intro h
      rw [h]
      exact dvd_pow_self 2 hf
  rw [center_specialLinearTwo_card]
  by_cases he : p = 2
  · rw [if_pos (hchar.mpr he)]
    have h2 : ¬2 ∣ Nat.card K-1 := by
      intro h
      have hc := Nat.dvd_sub (hEven.mpr he) h
      have hsub : Nat.card K-(Nat.card K-1)=1 := by omega
      rw [hsub] at hc
      omega
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 (Nat.card K-1)) with h | h
    · exact h.symm
    · exact (h2 (h ▸ Nat.gcd_dvd_right 2 (Nat.card K-1))).elim
  · rw [if_neg (fun h => he (hchar.mp h))]
    have hodd : ¬2 ∣ Nat.card K := fun h => he (hEven.mp h)
    have hd : 2 ∣ Nat.card K-1 := by omega
    exact (Nat.gcd_eq_left_iff_dvd.mpr hd).symm

theorem pslTwo_card_of_card_pow (hK : Nat.card K = p^f) :
    Nat.card (PSL(2,K)) = Nat.card K*(Nat.card K^2-1)/(2:ℕ).gcd (Nat.card K-1) := by
  rw [projectiveSpecialLinearTwo_card,← center_specialLinearTwo_card,
    specialLinearTwo_center_card_gcd hK]

/-- The literal outer automorphism group of PSL₂ over a finite field of
order p^f has the order used in the classical family screen. -/
theorem pslTwo_outer_card_of_card_pow (hK : Nat.card K = p^f) :
    Nat.card (OuterAut (PSL(2,K))) = (2:ℕ).gcd (Nat.card K-1)*f := by
  have hAut := pslTwo_aut_card (K:=K) p
  rw [fieldAut_card_of_card_pow hK] at hAut
  have hInner := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut (PSL(2,K)))
  rw [pslTwo_inner_card] at hInner
  change Nat.card (MulAut (PSL(2,K))) =
    Nat.card (OuterAut (PSL(2,K))) * Nat.card (PSL(2,K)) at hInner
  have hSL := Subgroup.card_eq_card_quotient_mul_card_subgroup SLcenter
  rw [specialLinearTwo_card,specialLinearTwo_center_card_gcd hK] at hSL
  change _ = Nat.card (PSL(2,K)) * ((2:ℕ).gcd (Nat.card K-1)) at hSL
  rw [hInner,hSL,mul_assoc,mul_comm (Nat.card (PSL(2,K)))] at hAut
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hAut

#print axioms fieldAut_card_of_card_pow
#print axioms pslTwo_outer_card_of_card_pow

end HS.AlmostSimple.RankTwo
