module

public import Witness.QuadKleinPSL
public import Witness.ProjectiveFourThreeRepetition
public import Witness.ProjectiveThreeFourOrders
public import Witness.ProjectiveFieldIndex
public import Witness.ProjectiveTransport

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K : Type} [Field K]

theorem total_three_zero_three : total 3 0 3 = 24261120 := by decide +kernel
theorem floorIndex_three_zero_three : floorIndex 3 0 3 = 18 := by decide +kernel
theorem total_four_zero_three : total 4 0 3 = 1974067200 := by decide +kernel
theorem floorIndex_four_zero_three : floorIndex 4 0 3 = 32 := by decide +kernel

/-! The literal order and degree bound for PSL(4,4). -/

private theorem det_four_four_surjective :
    Function.Surjective (GeneralLinearGroup.det : GL (Fin 4) HS.AlmostSimple.FourField →*
      HS.AlmostSimple.FourFieldˣ) := by
  intro u
  let m : Matrix (Fin 4) (Fin 4) HS.AlmostSimple.FourField :=
    Matrix.diagonal (fun i => if i = 0 then (u : HS.AlmostSimple.FourField) else 1)
  have hd : m.det = u.val := by
    simp [m, Matrix.det_diagonal]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero m (hd.symm ▸ u.ne_zero), Units.ext hd⟩

private abbrev dfour :=
  (GeneralLinearGroup.det : GL (Fin 4) HS.AlmostSimple.FourField →* HS.AlmostSimple.FourFieldˣ)

private def equivDetKerFour : SL(4, HS.AlmostSimple.FourField) ≃ dfour.ker where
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

theorem slFourFour_card : Nat.card (SL(4, HS.AlmostSimple.FourField)) = 987033600 := by
  classical
  letI := Fintype.ofFinite HS.AlmostSimple.FourField
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup dfour.ker
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective dfour det_four_four_surjective).toEquiv
  have hg : Nat.card (GL (Fin 4) HS.AlmostSimple.FourField) = 2961100800 := by
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, HS.AlmostSimple.fourField_card]
    decide +kernel
  rw [hq, Nat.card_units, HS.AlmostSimple.fourField_card, ← Nat.card_congr equivDetKerFour, hg] at h
  omega

theorem slFourFour_center_card :
    Nat.card (Subgroup.center (SL(4, HS.AlmostSimple.FourField))) = 1 := by
  classical
  let e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R:=HS.AlmostSimple.FourField) (0:Fin 4)
  have he := Nat.card_congr e.toEquiv
  rw [Fintype.card_fin] at he
  have hbot : rootsOfUnity 4 HS.AlmostSimple.FourField = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    change u^4 = 1 at hu
    have h3 : u^3 = 1 := by
      have h := pow_card_eq_one' (x:=u)
      rwa [Nat.card_units, HS.AlmostSimple.fourField_card] at h
    have hu1 : u = 1 := by
      have h : u = u^4 * (u^3)⁻¹ := by group
      rw [hu, h3, inv_one, mul_one] at h
      exact h
    rw [Subgroup.mem_bot]
    exact hu1
  rw [he, hbot]
  simp

theorem pslFourFour_card :
    Nat.card (PSL(4, HS.AlmostSimple.FourField)) = 987033600 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (SL(4, HS.AlmostSimple.FourField)))
  change Nat.card (SL(4, HS.AlmostSimple.FourField)) = Nat.card (PSL(4, HS.AlmostSimple.FourField)) *
    Nat.card (Subgroup.center (SL(4, HS.AlmostSimple.FourField))) at h
  rw [slFourFour_card, slFourFour_center_card] at h
  omega

private theorem pslFourFour_index_ge_sixtyFour
    (H : Subgroup (PSL(4, HS.AlmostSimple.FourField))) (hH : H ≠ ⊤) : 64 ≤ H.index := by
  have h := HS.AlmostSimple.FieldRankOne.projective_index (K:=HS.AlmostSimple.FourField) (n:=4)
    (by decide) H hH
  have h' : (4:ℕ)^3 ≤ H.index := by simpa [HS.AlmostSimple.fourField_card] using h
  norm_num at h' ⊢
  exact h'

private def factorsFour : List (ℕ×ℕ) := [(2,12),(3,4),(5,2),(7,1),(17,1)]

private theorem factor_primes_four : ∀ x∈factorsFour, x.1.Prime := by
  simp [factorsFour]; decide +kernel

private theorem orders_sum_four :
    ∑ a ∈ (987033600:ℕ).divisors.filter (fun a => a*64 ≤ 987033600), a = 545232528 := by
  rw [show (987033600:ℕ).divisors = factorDivisors factorsFour by
    rw [factorDivisors_correct factor_primes_four]; rfl]
  decide +kernel

theorem pslFourFour_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(4, HS.AlmostSimple.FourField))
    (hOut : Nat.card (G ⧸ N) ∣ 4) : CosetIndexRepetition G := by
  have hs : Nat.card N = 987033600 :=
    (Nat.card_congr e.toEquiv).trans pslFourFour_card
  have hI (H : Subgroup N) (hH : H ≠ ⊤) : 64 ≤ H.index := by
    have he := H.index_map_equiv e
    have hp : H.map e.toMonoidHom ≠ ⊤ := by
      intro hh
      exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
    exact he ▸ pslFourFour_index_ge_sixtyFour (H.map e.toMonoidHom) hp
  have hMass := kernelMass_le_divisor_tail (X := N) 64 hI
  rw [hs, ← Nat.cast_sum, orders_sum_four] at hMass
  have hm : quotientMassBound 4 = 7/4 := by decide +kernel
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 2) (by simpa using hOut)
  apply normal_extension N (t := 4) (by decide) hOut hQ
  rw [hm]
  exact (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt (by norm_num)

noncomputable def psl_equiv_klein_three {E : Type} [Finite K] [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (N : Type) [Group N] [Finite N] [IsSimpleGroup N]
    (e : N ≃* POmega Q 3) (hK : Nat.card K = 3) :
    N ≃* PSL(4, HS.AlmostSimple.TernaryRankOne.K) := by
  have hcardTK : Nat.card HS.AlmostSimple.TernaryRankOne.K = 3 := by
    change Nat.card (ZMod 3) = 3
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hEq : Nat.card K = Nat.card HS.AlmostSimple.TernaryRankOne.K := hK.trans hcardTK.symm
  have hcard : Nat.card (PSL(4,K)) = 6065280 := by
    rw [Nat.card_congr (HS.AlmostSimple.FieldGeometry.sameField 4 hEq).toEquiv]
    exact HS.AlmostSimple.TernaryRankOne.pslFourThree_card
  have hord : total (Nat.card K) 0 3 < floorIndex (Nat.card K) 0 3 * Nat.card (PSL(4,K)) := by
    rw [hK, hcard, total_three_zero_three, floorIndex_three_zero_three]
    norm_num
  exact (psl_equiv_of_klein Q h hs N e hord).trans
    (HS.AlmostSimple.FieldGeometry.sameField 4 hEq)

noncomputable def psl_equiv_klein_four {E : Type} [Finite K] [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (N : Type) [Group N] [Finite N] [IsSimpleGroup N]
    (e : N ≃* POmega Q 3) (hK : Nat.card K = 4) :
    N ≃* PSL(4, HS.AlmostSimple.FourField) := by
  have hcardFF : Nat.card HS.AlmostSimple.FourField = 4 := HS.AlmostSimple.fourField_card
  have hEq : Nat.card K = Nat.card HS.AlmostSimple.FourField := hK.trans hcardFF.symm
  have hcard : Nat.card (PSL(4,K)) = 987033600 := by
    rw [Nat.card_congr (HS.AlmostSimple.FieldGeometry.sameField 4 hEq).toEquiv]
    exact pslFourFour_card
  have hord : total (Nat.card K) 0 3 < floorIndex (Nat.card K) 0 3 * Nat.card (PSL(4,K)) := by
    rw [hK, hcard, total_four_zero_three, floorIndex_four_zero_three]
    norm_num
  exact (psl_equiv_of_klein Q h hs N e hord).trans
    (HS.AlmostSimple.FieldGeometry.sameField 4 hEq)

theorem klein_three_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {E : Type} [Finite K] [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N]
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (e : N ≃* POmega Q 3) (hK : Nat.card K = 3)
    (hDiv : Nat.card (G ⧸ N) ∣ 4) : CosetIndexRepetition G := by
  have ePSL : N ≃* PSL(4, HS.AlmostSimple.TernaryRankOne.K) :=
    psl_equiv_klein_three Q h hs N e hK
  exact HS.AlmostSimple.TernaryRankOne.pslFourThree_extension_of_identification N ePSL hDiv

theorem klein_four_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {E : Type} [Finite K] [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N]
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (e : N ≃* POmega Q 3) (hK : Nat.card K = 4)
    (hDiv : Nat.card (G ⧸ N) ∣ 4) : CosetIndexRepetition G := by
  have ePSL : N ≃* PSL(4, HS.AlmostSimple.FourField) :=
    psl_equiv_klein_four Q h hs N e hK
  exact pslFourFour_extension_of_identification N ePSL hDiv

#print axioms pslFourFour_extension_of_identification
#print axioms psl_equiv_klein_three
#print axioms psl_equiv_klein_four
#print axioms klein_three_extension
#print axioms klein_four_extension

end
end HS.AlmostSimple.Quadratic
