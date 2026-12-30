module

public import Witness.ProjectiveFourThreeDegree
public import Witness.ProjectiveFourThreeSimple
public import Witness.SimpleCosetIndex
public import Witness.PrimePowerQuotient
public import Witness.TableCertificate

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.TernaryRankOne

private def detMap : GL (Fin 4) K →* Kˣ := GeneralLinearGroup.det

private theorem detMap_onto : Function.Surjective detMap := by
  intro u
  let m : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![(u:K),1,1,1]
  have hd : m.det = (u:K) := by simp [m,Matrix.det_diagonal,Fin.prod_univ_succ]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero m (hd.symm ▸ u.ne_zero),Units.ext hd⟩

private def equivDetKer : Four ≃ detMap.ker where
  toFun g := ⟨SpecialLinearGroup.toGL g, Units.ext g.prop⟩
  invFun g := ⟨g.val.val, by
    have hg : GeneralLinearGroup.det g.val = 1 := g.property
    rw [← GeneralLinearGroup.val_det_apply, hg]
    rfl⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply GeneralLinearGroup.ext
    intro i j
    rfl

theorem slFourThree_card : Nat.card Four = 12130560 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup detMap.ker
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detMap detMap_onto).toEquiv
  have hK : Nat.card K = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hGL : Nat.card (GL (Fin 4) K) = 24261120 := by
    rw [Matrix.card_GL_field]
    decide +kernel
  rw [hq,Nat.card_units,hK,← Nat.card_congr equivDetKer,hGL] at h
  omega

theorem slFourThree_center_card : Nat.card (Subgroup.center Four) = 2 := by
  let e := SpecialLinearGroup.center_equiv_rootsOfUnity' (R:=K) (0:Fin 4)
  have he := Nat.card_congr e.toEquiv
  rw [Fintype.card_fin] at he
  have hun : rootsOfUnity 4 K = ⊤ := by
    apply top_unique
    intro u _
    change u^4=1
    apply Units.ext
    change (u.val:K)^4=1
    have h : ∀ x : K, x≠0 → x^4=1 := by decide +kernel
    exact h u.val u.ne_zero
  rw [he,hun,Nat.card_congr (Subgroup.topEquiv (G:=Kˣ)).toEquiv,
    Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]

theorem pslFourThree_card : Nat.card (PSL(4,K)) = 6065280 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Four)
  change Nat.card Four = Nat.card (PSL(4,K)) * Nat.card (Subgroup.center Four) at h
  rw [slFourThree_card,slFourThree_center_card] at h
  omega

theorem pslFourThree_index_ge_thirtyThree (H : Subgroup (PSL(4,K))) (hH : H≠⊤) :
    33 ≤ H.index := by
  letI := pslFourThree_isSimpleGroup
  letI : FaithfulSMul (PSL(4,K)) (PSL(4,K) ⧸ H) :=
    ⟨fun h => cosetAction_injective_of_simple H hH (Equiv.ext h)⟩
  exact ProjectiveFourThreeBlock.faithful_degree_ge_thirtyThree (α:=PSL(4,K) ⧸ H)

private def factors : List (ℕ×ℕ) := [(2,7),(3,6),(5,1),(13,1)]

private theorem factor_primes : ∀ x∈factors, x.1.Prime := by
  simp [factors]; decide +kernel

private theorem orders_sum :
    ∑ a ∈ (6065280:ℕ).divisors.filter (fun a => a*33≤6065280), a = 3015504 := by
  rw [show (6065280:ℕ).divisors = factorDivisors factors by
    rw [factorDivisors_correct factor_primes]; rfl]
  decide +kernel

/-- The proper-index bound suffices for every extension whose quotient
has order dividing four. The outer automorphism bound is separate. -/
theorem pslFourThree_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(4,K))
    (hOut : Nat.card (G ⧸ N) ∣ 4) : CosetIndexRepetition G := by
  have hs : Nat.card N = 6065280 := (Nat.card_congr e.toEquiv).trans pslFourThree_card
  have hI (H : Subgroup N) (hH : H ≠ ⊤) : 33 ≤ H.index := by
    have he := H.index_map_equiv e
    have hp : H.map e.toMonoidHom ≠ ⊤ := by
      intro hh
      exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
    exact he ▸ pslFourThree_index_ge_thirtyThree (H.map e.toMonoidHom) hp
  have hMass := kernelMass_le_divisor_tail (X := N) 33 hI
  rw [hs,← Nat.cast_sum,orders_sum] at hMass
  have hm : quotientMassBound 4 = 7/4 := by decide +kernel
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 2) (by simpa using hOut)
  apply normal_extension N (t := 4) (by decide) hOut hQ
  rw [hm]
  exact (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt (by norm_num)

theorem pslFourThree_cosetIndexRepetition : CosetIndexRepetition (PSL(4,K)) :=
  pslFourThree_extension_of_identification ⊤ Subgroup.topEquiv (by
    change (⊤ : Subgroup (PSL(4,K))).index ∣ 4
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms slFourThree_card
#print axioms slFourThree_center_card
#print axioms pslFourThree_card
#print axioms pslFourThree_index_ge_thirtyThree
#print axioms pslFourThree_extension_of_identification
#print axioms pslFourThree_cosetIndexRepetition
end HS.AlmostSimple.TernaryRankOne
