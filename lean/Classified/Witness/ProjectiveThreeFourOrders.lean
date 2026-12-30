module

public import Witness.ProjectiveOrders
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace HS.AlmostSimple

noncomputable section

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev FourField := GaloisField 2 2
abbrev FourPlane := ℙ FourField (Fin 3 → FourField)

theorem fourField_card : Nat.card FourField = 4 := by
  simpa [FourField] using (GaloisField.card 2 (n:=2) (by decide))

private theorem det_three_four_surjective :
    Function.Surjective (GeneralLinearGroup.det : GL (Fin 3) FourField →* FourFieldˣ) := by
  intro u
  let m : Matrix (Fin 3) (Fin 3) FourField := !![(u:FourField),0,0;0,1,0;0,0,1]
  have hd : m.det = u.val := by simp [m,Matrix.det_fin_three]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero m (hd.symm ▸ u.ne_zero),Units.ext hd⟩

private abbrev d := (GeneralLinearGroup.det : GL (Fin 3) FourField →* FourFieldˣ)

private def equivDetKer : SL(3,FourField) ≃ d.ker where
  toFun g := ⟨SpecialLinearGroup.toGL g,Units.ext g.prop⟩
  invFun g := ⟨g.val.val,by
    have hg : GeneralLinearGroup.det g.val=1 := g.property
    rw [←GeneralLinearGroup.val_det_apply,hg]
    rfl⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply GeneralLinearGroup.ext
    intro i j
    rfl

theorem slThreeFour_card : Nat.card (SL(3,FourField)) = 60480 := by
  classical
  letI := Fintype.ofFinite FourField
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective d
    det_three_four_surjective).toEquiv
  have hg : Nat.card (GL (Fin 3) FourField) = 181440 := by
    rw [Matrix.card_GL_field,←Nat.card_eq_fintype_card,fourField_card]
    decide +kernel
  rw [hq,Nat.card_units,fourField_card,←Nat.card_congr equivDetKer,hg] at h
  omega

theorem slThreeFour_center_card : Nat.card (Subgroup.center (SL(3,FourField))) = 3 := by
  classical
  let e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R:=FourField) (0:Fin 3)
  have he := Nat.card_congr e.toEquiv
  rw [Fintype.card_fin] at he
  have htop : rootsOfUnity 3 FourField = ⊤ := by
    apply top_unique
    intro u _
    change u^3=1
    have h := pow_card_eq_one' (x:=u)
    rw [Nat.card_units,fourField_card] at h
    exact h
  rw [he,htop,Nat.card_congr (Subgroup.topEquiv (G:=FourFieldˣ)).toEquiv,
    Nat.card_units,fourField_card]

theorem pslThreeFour_card : Nat.card (PSL(3,FourField)) = 20160 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(3,FourField)))
  change Nat.card (SL(3,FourField)) = Nat.card (PSL(3,FourField)) *
    Nat.card (Subgroup.center (SL(3,FourField))) at h
  rw [slThreeFour_card,slThreeFour_center_card] at h
  omega

theorem fourPlane_card : Nat.card FourPlane = 21 := by
  rw [Projectivization.card'' FourField (Fin 3 → FourField),Nat.card_fun,Nat.card_fin,fourField_card]
  decide +kernel

#print axioms fourField_card
#print axioms slThreeFour_center_card
#print axioms pslThreeFour_card
#print axioms fourPlane_card
end
end HS.AlmostSimple
