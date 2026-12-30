module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators LinearAlgebra.Projectivization

namespace HS.AlmostSimple

section

variable (K : Type*) [Field K]

/-- The determinant GL₂ → Kˣ is onto, as witnessed by a diagonal matrix. -/
theorem matrixDetTwo_surjective :
    Function.Surjective (GeneralLinearGroup.det : GL (Fin 2) K →* Kˣ) := by
  intro u
  let m : Matrix (Fin 2) (Fin 2) K := !![(u:K), 0; 0, 1]
  have hd : m.det = (u:K) := by simp [m,Matrix.det_fin_two_of]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero m (hd.symm ▸ u.ne_zero),?_⟩
  exact Units.ext hd

/-- The determinant kernel consists of the actual determinant-one matrices. -/
def slTwoEquivDetKer :
    SL(2,K) ≃ (GeneralLinearGroup.det : GL (Fin 2) K →* Kˣ).ker where
  toFun g := ⟨SpecialLinearGroup.toGL g, by
    change GeneralLinearGroup.det (SpecialLinearGroup.toGL g) = 1
    exact Units.ext g.prop⟩
  invFun g := ⟨g.1.val,congrArg Units.val g.property⟩
  left_inv g := rfl
  right_inv g := Subtype.ext (Units.ext rfl)

theorem specialLinearTwo_card [Finite K] :
    Nat.card (SL(2,K)) = Nat.card K * (Nat.card K ^ 2 - 1) := by
  classical
  letI := Fintype.ofFinite K
  let d : GL (Fin 2) K →* Kˣ := GeneralLinearGroup.det
  have hdet := Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective d
    (matrixDetTwo_surjective K)).toEquiv
  rw [hq,Nat.card_units, ← Nat.card_congr (slTwoEquivDetKer K)] at hdet
  have hGL := Matrix.card_GL_field (𝔽 := K) 2
  simp only [Fin.prod_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    ← Nat.card_eq_fintype_card] at hGL
  let q := Nat.card K
  have hp : 0 < q-1 := by
    have hh : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  change _ = (q-1)*_ at hdet
  change _ = (q^2-1)*(q^2-q) at hGL
  have ht : q^2-q = (q-1)*q := by rw [Nat.sub_mul, one_mul,pow_two]
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    (q-1)*Nat.card (SL(2,K)) = Nat.card (GL (Fin 2) K) := hdet.symm
    _ = (q^2-1)*(q^2-q) := hGL
    _ = (q-1)*(q*(q^2-1)) := by rw [ht]; ac_rfl

/-- The literal projective line of a finite field of order q has q+1 points. -/
theorem projectiveLine_card [Finite K] :
    Nat.card (ℙ K (Fin 2 → K)) = Nat.card K + 1 := by
  classical
  let q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hV : Nat.card (Fin 2 → K) = q^2 := by
    rw [Nat.card_fun,Nat.card_fin]
  have he := Projectivization.card K (Fin 2 → K)
  rw [hV] at he
  change q^2-1 = _*(q-1) at he
  have hFact : (q+1)*(q-1) = q^2-1 := by
    rw [Nat.mul_sub, mul_one, Nat.add_mul,one_mul,pow_two]
    omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
  exact he.symm.trans hFact.symm

end

#print axioms slTwoEquivDetKer
#print axioms specialLinearTwo_card
#print axioms projectiveLine_card

end HS.AlmostSimple
