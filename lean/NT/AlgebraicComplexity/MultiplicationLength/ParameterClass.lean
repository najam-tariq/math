import NT.AlgebraicComplexity.MultiplicationLength.VandermondeFamily

namespace KruskalLength

open Matrix Set Finset
open scoped BigOperators Matrix Topology

/-- Full row rank is open: a right inverse at a fixed matrix supplies a
continuous square determinant that remains nonzero in a neighborhood. -/
theorem isOpen_surjective_mulVec {ρ ι : Type*} [Fintype ρ] [Fintype ι] :
    IsOpen {A : Matrix ρ ι ℝ | Function.Surjective A.mulVec} := by
  classical
  have he : {A : Matrix ρ ι ℝ | Function.Surjective A.mulVec} =
      ⋃ R : Matrix ι ρ ℝ, {A : Matrix ρ ι ℝ | (A*R).det ≠ 0} := by
    ext A
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro hA
      obtain ⟨L,hL⟩ := A.toLin'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
      refine ⟨L.toMatrix',?_⟩
      have h : A*L.toMatrix'=1 := by
        simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hL
      rw [h,Matrix.det_one]
      exact one_ne_zero
    · rintro ⟨R,hR⟩ y
      have h : IsUnit (A*R) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hR)
      obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h y
      exact ⟨R.mulVec v,(Matrix.mulVec_mulVec v A R).trans hv⟩
  rw [he]
  apply isOpen_iUnion
  intro R
  have h : Continuous fun A : Matrix ρ ι ℝ => (A*R).det :=
    (continuous_id.matrix_mul continuous_const).matrix_det
  exact isClosed_singleton.isOpen_compl.preimage h

theorem isOpen_positive_matrices {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsOpen {A : Matrix ι κ ℝ | ∀ i j, 0 < A i j} := by
  classical
  have h : {A : Matrix ι κ ℝ | ∀ i j, 0 < A i j} =
      ⋂ i, ⋂ j, {A : Matrix ι κ ℝ | 0 < A i j} := by ext; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp (continuous_apply i))

theorem isOpen_positive_full_row_rank {ρ ι : Type*} [Fintype ρ] [Fintype ι] :
    IsOpen {A : Matrix ρ ι ℝ | (∀ i j, 0 < A i j) ∧ Function.Surjective A.mulVec} :=
  isOpen_positive_matrices.inter isOpen_surjective_mulVec

theorem isOpen_positive_invertible {ρ : Type*} [Fintype ρ] [DecidableEq ρ] :
    IsOpen {A : Matrix ρ ρ ℝ | (∀ i j, 0 < A i j) ∧ IsUnit A.det} := by
  have h : IsOpen {A : Matrix ρ ρ ℝ | IsUnit A.det} := by
    simp_rw [isUnit_iff_ne_zero]
    exact isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det
  exact isOpen_positive_matrices.inter h

theorem exists_positive_single_coordinate_restriction {ι κ Ω μ : Type*} [Fintype ι] [Fintype μ]
    (X : ι → κ → Ω → ℝ) (hX : ∀ i j k, 0 < X i j k) (e : μ ↪ ι) :
    ∃ T : μ → ι → ℝ, LinearIndependent ℝ T ∧ ∀ i j k, 0 < compress X T i j k := by
  classical
  let T : μ → ι → ℝ := fun j => Pi.single (e j) 1
  have hT : LinearIndependent ℝ T := by
    simpa [T] using (Pi.basisFun ℝ ι).linearIndependent.comp e e.injective
  refine ⟨T,hT,?_⟩
  intro i j k
  simpa [compress,T,Pi.single_apply,ite_mul] using hX (e i) j k

noncomputable def nonzeroRestrictionLength {ι κ Ω μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] (X : ι → κ → Ω → ℝ) : ℕ :=
  sInf {n | ∃ T : μ → ι → ℝ, LinearIndependent ℝ T ∧ compress X T ≠ 0 ∧
    lengthScore (arrayOutput (compress X T))=n}

/-- The same family defeats the inequality even if zero restrictions are
discarded: admissible nonzero restrictions exist and the offset alone is 2r. -/
theorem growingArray_fails_with_nonzero_restrictions {r : ℕ} (hr : 2 ≤ r)
    (B C : Matrix (Fin r) (Fin r) ℝ) (hB : ∀ i j, 0 < B i j) (hC : ∀ i j, 0 < C i j)
    (hBd : IsUnit B.det) (hCd : IsUnit C.det) :
    (∃ T : Fin r → Fin (3*r) → ℝ, LinearIndependent ℝ T ∧ compress (growingArray r B C) T ≠ 0) ∧
    lengthScore (arrayOutput (growingArray r B C)) <
      nonzeroRestrictionLength (μ := Fin r) (growingArray r B C)+(3*r-r) := by
  obtain ⟨hpos,_,hl,_,_⟩ := growingArray_exact_comparison r hr B C hB hC hBd hCd
  let e : Fin r ↪ Fin (3*r) := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  obtain ⟨T,hT,hTp⟩ := exists_positive_single_coordinate_restriction _ hpos e
  constructor
  · refine ⟨T,hT,?_⟩
    intro h
    let i : Fin r := ⟨0,by omega⟩
    have hp := hTp i i i
    rw [h] at hp
    exact (lt_irrefl _ hp)
  · rw [hl]
    omega

#print axioms isOpen_positive_full_row_rank
#print axioms growingArray_fails_with_nonzero_restrictions

end KruskalLength
