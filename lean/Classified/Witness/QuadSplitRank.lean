module

public import Witness.QuadSplitStabilizer

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000

variable {K : Type} [Field K]

theorem isAlt_iff_basis_values {n : ℕ} {U : Type} [AddCommGroup U] [Module K U]
    (b : Module.Basis (Fin n) K U) (B : LinearMap.BilinForm K U) :
    LinearMap.IsAlt B ↔
      (∀ i, B (b i) (b i) = 0) ∧ (∀ i j, B (b i) (b j) + B (b j) (b i) = 0) := by
  constructor
  · intro h
    refine ⟨fun i => LinearMap.IsAlt.self_eq_zero h (b i), fun i j => ?_⟩
    have h1 := LinearMap.IsAlt.self_eq_zero h (b i + b j)
    rw [map_add B (b i) (b j), LinearMap.add_apply, map_add, map_add] at h1
    rw [LinearMap.IsAlt.self_eq_zero h (b i), LinearMap.IsAlt.self_eq_zero h (b j)] at h1
    linear_combination h1
  · rintro ⟨hdiag, hoff⟩
    have hexp : ∀ x y : U, B x y =
        ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * B (b i) (b j) := by
      intro x y
      have hB : (Matrix.toBilin b) ((LinearMap.BilinForm.toMatrix b) B) = B := by
        unfold Matrix.toBilin
        exact LinearEquiv.symm_apply_apply (LinearMap.BilinForm.toMatrix b) B
      calc B x y
          = ((Matrix.toBilin b) ((LinearMap.BilinForm.toMatrix b) B)) x y := by
              rw [hB]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              b.repr x i * ((LinearMap.BilinForm.toMatrix b) B i j) * b.repr y j :=
              Matrix.toBilin_apply _ _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin n,
              b.repr x i * b.repr y j * B (b i) (b j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              rw [LinearMap.BilinForm.toMatrix_apply]
              ring
    have hskew : ∀ x y : U, B x y + B y x = 0 := by
      intro x y
      have hsum : B x y + B y x =
          ∑ i : Fin n, ∑ j : Fin n,
            b.repr x i * b.repr y j * (B (b i) (b j) + B (b j) (b i)) := by
        calc B x y + B y x
            = (∑ i, ∑ j, b.repr x i * b.repr y j * B (b i) (b j)) +
              (∑ i, ∑ j, b.repr y i * b.repr x j * B (b i) (b j)) := by
                rw [hexp x y, hexp y x]
          _ = (∑ i, ∑ j, b.repr x i * b.repr y j * B (b i) (b j)) +
              (∑ i, ∑ j, b.repr x i * b.repr y j * B (b j) (b i)) := by
                congr 1
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro j _
                ring
          _ = ∑ i, ∑ j,
                b.repr x i * b.repr y j * (B (b i) (b j) + B (b j) (b i)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro i _
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro j _
                ring
      rw [hsum]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      rw [hoff i j, mul_zero]
    have hadd : ∀ x y : U, B (x + y) (x + y) = B x x + B y y := by
      intro x y
      rw [map_add B x y, LinearMap.add_apply, map_add (B x), map_add (B y)]
      have h := hskew x y
      linear_combination h
    let f : U →+ K :=
      { toFun := fun x => B x x
        map_zero' := by simp
        map_add' := hadd }
    intro x
    rw [show x = ∑ i : Fin n, b.repr x i • b i from (b.sum_repr x).symm]
    change f (∑ i : Fin n, b.repr x i • b i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change B (b.repr x i • b i) (b.repr x i • b i) = 0
    have hc : B (b.repr x i • b i) (b.repr x i • b i) =
        (b.repr x i * b.repr x i) * B (b i) (b i) := by
      have h1 : B (b.repr x i • b i) = b.repr x i • B (b i) :=
        LinearMap.map_smul B (b.repr x i) (b i)
      rw [h1, LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hc, hdiag i, mul_zero]

theorem card_alt_bilin_four {U : Type} [AddCommGroup U] [Module K U]
    [Finite K] [Finite U] (hU : Module.finrank K U = 4) :
    Nat.card {B : LinearMap.BilinForm K U // LinearMap.IsAlt B} = Nat.card K ^ 6 := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype U := Fintype.ofFinite U
  let hb0 : Module.Basis (Fin (Module.finrank K U)) K U := Module.finBasis K U
  let efin : Fin (Module.finrank K U) ≃ Fin 4 := finCongr hU
  let b : Module.Basis (Fin 4) K U := hb0.reindex efin
  let P := {p : Fin 4 × Fin 4 // p.2 < p.1}
  have hP : Fintype.card P = 6 := by
    decide +kernel
  have hPc : Nat.card P = 6 := by
    rw [Nat.card_eq_fintype_card, hP]
  let skewMatrix : (P → K) → Matrix (Fin 4) (Fin 4) K := fun c i j =>
    if h : j < i then c ⟨(i, j), h⟩
    else if h' : i < j then -c ⟨(j, i), h'⟩
    else 0
  have hskewM : ∀ (c : P → K) (i j : Fin 4),
      skewMatrix c i j + skewMatrix c j i = 0 := by
    intro c i j
    by_cases h : j < i
    · have h' : ¬ (i < j) := fun hh => (lt_asymm h hh)
      have e1 : skewMatrix c i j = c ⟨(i, j), h⟩ := by
        simp [skewMatrix, h]
      have e2 : skewMatrix c j i = -c ⟨(i, j), h⟩ := by
        simp only [skewMatrix]
        rw [dif_neg h', dif_pos h]
      rw [e1, e2]
      ring
    · by_cases h' : i < j
      · have hji : ¬ (j < i) := fun hh => (lt_asymm h' hh)
        have e1 : skewMatrix c i j = -c ⟨(j, i), h'⟩ := by
          simp only [skewMatrix]
          rw [dif_neg hji, dif_pos h']
        have e2 : skewMatrix c j i = c ⟨(j, i), h'⟩ := by
          simp [skewMatrix, h']
        rw [e1, e2]
        ring
      · have hij : i = j := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
        subst hij
        simp [skewMatrix]
  have hMskew : ∀ (B : LinearMap.BilinForm K U), LinearMap.IsAlt B →
      (LinearMap.BilinForm.toMatrix b) B =
        skewMatrix (fun p : P => B (b p.1.1) (b p.1.2)) := by
    intro B hB
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases hji : j < i
    · simp [skewMatrix, hji]
    · by_cases hij : i < j
      · have hne := LinearMap.IsAlt.neg hB (b j) (b i)
        simp only [skewMatrix, dif_neg hji, dif_pos hij]
        exact hne.symm
      · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst heq
        simp [skewMatrix, LinearMap.IsAlt.self_eq_zero hB]
  let toF : {B : LinearMap.BilinForm K U // LinearMap.IsAlt B} → (P → K) :=
    fun B p => B.1 (b p.1.1) (b p.1.2)
  let fromF : (P → K) → {B : LinearMap.BilinForm K U // LinearMap.IsAlt B} := fun c =>
    ⟨(Matrix.toBilin b) (skewMatrix c), by
      have hmat : (LinearMap.BilinForm.toMatrix b) ((Matrix.toBilin b) (skewMatrix c)) =
          skewMatrix c := by
        exact LinearEquiv.apply_symm_apply (LinearMap.BilinForm.toMatrix b) (skewMatrix c)
      rw [isAlt_iff_basis_values b]
      constructor
      · intro i
        have hi := congrFun (congrFun hmat i) i
        rw [LinearMap.BilinForm.toMatrix_apply] at hi
        rw [hi]
        simp [skewMatrix]
      · intro i j
        have hi := congrFun (congrFun hmat i) j
        have hj := congrFun (congrFun hmat j) i
        rw [LinearMap.BilinForm.toMatrix_apply] at hi hj
        rw [hi, hj]
        exact hskewM c i j
    ⟩
  have left_inv : ∀ c, toF (fromF c) = c := by
    intro c
    funext p
    have hmat : (LinearMap.BilinForm.toMatrix b) ((Matrix.toBilin b) (skewMatrix c)) =
        skewMatrix c := by
      exact LinearEquiv.apply_symm_apply (LinearMap.BilinForm.toMatrix b) (skewMatrix c)
    have h := congrFun (congrFun hmat p.1.1) p.1.2
    rw [LinearMap.BilinForm.toMatrix_apply] at h
    change ((Matrix.toBilin b) (skewMatrix c)) (b p.1.1) (b p.1.2) = c p
    rw [h]
    simp [skewMatrix, p.2]
  have right_inv : ∀ B : {B : LinearMap.BilinForm K U // LinearMap.IsAlt B},
      fromF (toF B) = B := by
    intro B
    apply Subtype.ext
    apply (LinearMap.BilinForm.toMatrix b).injective
    change (LinearMap.BilinForm.toMatrix b) ((Matrix.toBilin b) (skewMatrix (toF B))) =
      (LinearMap.BilinForm.toMatrix b) B.1
    unfold Matrix.toBilin
    rw [LinearEquiv.apply_symm_apply]
    exact (hMskew B.1 B.2).symm
  let ee : {B : LinearMap.BilinForm K U // LinearMap.IsAlt B} ≃ (P → K) :=
    { toFun := toF, invFun := fromF, left_inv := right_inv, right_inv := left_inv }
  rw [Nat.card_congr ee, Nat.card_fun, hPc]

#print axioms isAlt_iff_basis_values
#print axioms card_alt_bilin_four
end
end HS.AlmostSimple.Quadratic
