import NT.AlgebraicComplexity.MultiplicationLength.Statement

namespace KruskalLength

open MvPolynomial Matrix Finset
open scoped BigOperators Matrix

section Forms

variable {ι κ ρ Ω : Type*} [Fintype ι] [Fintype κ]

noncomputable def inputForm (e : ι → ρ) (a : ι → ℝ) : Poly ρ :=
  ∑ i, a i • X (e i)

theorem inputForm_mem (e : ι → ρ) (a : ι → ℝ) (s : List (Poly ρ)) :
    inputForm e a ∈ workspace s :=
  (workspace s).sum_mem fun i _ => (workspace s).smul_mem _ (input_mem _ (e i))

theorem inputForm_active {e : ι → ρ} (he : Function.Injective e) (a : ι → ℝ)
    {i : ι} (hi : a i ≠ 0) (c : ℝ) : inputForm e a ≠ C c := by
  classical
  intro h
  have hzero := congrArg (eval (0 : ρ → ℝ)) h
  have hc : c=0 := by simpa [inputForm,smul_eq_C_mul] using hzero.symm
  have hv := congrArg (eval (fun v => if v=e i then (1:ℝ) else 0)) h
  have hv' : (∑ j, if e j=e i then a j else 0)=0 := by
    simpa [inputForm,smul_eq_C_mul,hc] using hv
  rw [Finset.sum_eq_single i] at hv'
  · exact hi (by simpa using hv')
  · intro j _ hj
    simp [show e j ≠ e i from fun h => hj (he h)]
  · simp

theorem inputForm_product (s : ι → ℝ) (t : κ → ℝ) :
    inputForm Sum.inl s * inputForm Sum.inr t =
      ∑ i, ∑ j, (s i*t j) • (X (.inl i)*X (.inr j) : Poly (ι ⊕ κ)) := by
  unfold inputForm
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_C_mul,map_mul]
  ring

/-- Real bilinear evaluation of the coefficient array. -/
noncomputable def arrayEval (X : ι → κ → Ω → ℝ) (u : ι → ℝ) (v : κ → ℝ) (k : Ω) : ℝ :=
  ∑ i, ∑ j, X i j k*u i*v j

theorem arrayOutput_eval (X : ι → κ → Ω → ℝ) (u : ι → ℝ) (v : κ → ℝ) (k : Ω) :
    eval (Sum.elim u v) (arrayOutput X k)=arrayEval X u v k := by
  simp only [arrayOutput,arrayEval,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_X,Sum.elim_inl,
    Sum.elim_inr,mul_assoc]

theorem arrayOutput_homogeneous (X : ι → κ → Ω → ℝ) (k : Ω) :
    (arrayOutput X k).IsHomogeneous 2 := by
  unfold arrayOutput
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).C_mul _

end Forms

section Family

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- X[i,j,k] = sum_l C[k,l] A[l,i] B[l,j], exactly as in the manuscript. -/
noncomputable def factorArray (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) :
    ι → ρ → ρ → ℝ := fun i j k => ∑ l, C k l*A l i*B l j

noncomputable def factorProduct (A : Matrix ρ ι ℝ) (B : Matrix ρ ρ ℝ) (l : ρ) :
    Poly (ι ⊕ ρ) := inputForm Sum.inl (A l) * inputForm Sum.inr (B l)

omit [Fintype ι] in
theorem factorArray_pos {A : Matrix ρ ι ℝ} {B C : Matrix ρ ρ ℝ} [Nonempty ρ]
    (hA : ∀ l i, 0 < A l i) (hB : ∀ l j, 0 < B l j) (hC : ∀ k l, 0 < C k l)
    (i : ι) (j k : ρ) : 0 < factorArray A B C i j k :=
  Finset.sum_pos (fun l _ => mul_pos (mul_pos (hC k l) (hA l i)) (hB l j)) univ_nonempty

theorem factorArray_output (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (k : ρ) :
    arrayOutput (factorArray A B C) k = ∑ l, C k l • factorProduct A B l := by
  unfold arrayOutput factorArray factorProduct
  simp_rw [inputForm_product,Finset.smul_sum,smul_smul,Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem factorArray_program [Nonempty ι] [Nonempty ρ]
    (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (hA : ∀ l i, 0 < A l i) (hB : ∀ l j, 0 < B l j) :
    CanCompute (arrayOutput (factorArray A B C)) (Fintype.card ρ) := by
  classical
  let s : List ρ := (univ : Finset ρ).toList
  let regs := s.map (factorProduct A B)
  have hrun (L : List ρ) : ActiveRun (ι ⊕ ρ) (L.map (factorProduct A B)) := by
    induction L with
    | nil => exact ActiveRun.none
    | cons j L ih =>
      let e : ι := Classical.choice inferInstance
      let f : ρ := Classical.choice inferInstance
      exact ActiveRun.mul ih (inputForm_mem _ _ _) (inputForm_mem _ _ _)
        (inputForm_active Sum.inl_injective _ (hA j e).ne')
        (inputForm_active Sum.inr_injective _ (hB j f).ne')
  refine ⟨regs,hrun s,by simp [regs,s],?_⟩
  intro k
  rw [factorArray_output]
  apply (workspace regs).sum_mem
  intro l _
  apply (workspace regs).smul_mem
  exact register_mem (List.mem_map_of_mem (by simp [s] : l ∈ s))

/-- The square output-by-second-input slice for a selected first coordinate. -/
noncomputable def factorSlice (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (i : ι) : Matrix ρ ρ ℝ :=
  Matrix.of fun k j => factorArray A B C i j k

variable [DecidableEq ρ]

omit [Fintype ι] in
theorem factorSlice_eq (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (i : ι) :
    factorSlice A B C i = C * diagonal (fun l => A l i) * B := by
  classical
  ext k j
  change _ = ∑ l, (C * diagonal (fun l => A l i)) k l * B l j
  simp [factorSlice,factorArray,Matrix.mul_diagonal]

omit [Fintype ι] in
theorem factorSlice_unit_det (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hA : ∀ l i, 0 < A l i) (hB : IsUnit B.det) (hC : IsUnit C.det) (i : ι) :
    IsUnit (factorSlice A B C i).det := by
  classical
  rw [factorSlice_eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  exact (hC.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun l _ => (hA l i).ne'))).mul hB

omit [DecidableEq ρ] in
theorem factorEval_single (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (i : ι)
    [DecidableEq ι] (v : ρ → ℝ) :
    arrayEval (factorArray A B C) (Pi.single i 1) v = (factorSlice A B C i).mulVec v := by
  funext k
  simp only [arrayEval,Pi.single_apply,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp [factorSlice]
  · intro a _ ha
    simp [ha]
  · simp

theorem factorEval_single_surj (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (i : ι)
    [DecidableEq ι] (hA : ∀ l i, 0 < A l i) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    Function.Surjective (arrayEval (factorArray A B C) (Pi.single i 1)) := by
  have he : arrayEval (factorArray A B C) (Pi.single i 1) = (factorSlice A B C i).mulVec :=
    funext (factorEval_single A B C i)
  rw [he]
  exact Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (factorSlice_unit_det A B C hA hB hC i))

theorem factorEval_single_inj (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ) (i : ι)
    [DecidableEq ι] (hA : ∀ l i, 0 < A l i) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    Function.Injective (arrayEval (factorArray A B C) (Pi.single i 1)) := by
  have he : arrayEval (factorArray A B C) (Pi.single i 1) = (factorSlice A B C i).mulVec :=
    funext (factorEval_single A B C i)
  rw [he]
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (factorSlice_unit_det A B C hA hB hC i))

theorem factorArray_output_independent [Nonempty ι] (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hA : ∀ l i, 0 < A l i) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    LinearIndependent ℝ (arrayOutput (factorArray A B C)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf j
  let i : ι := Classical.choice inferInstance
  let u : ι → ℝ := Pi.single i 1
  obtain ⟨v,hv⟩ := factorEval_single_surj A B C i hA hB hC (Pi.single j 1)
  have h := congrArg (eval (Sum.elim u v)) hf
  simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,arrayOutput_eval] at h
  change (∑ k, f k*arrayEval (factorArray A B C) (Pi.single i 1) v k)=0 at h
  simp only [hv,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true] at h
  exact h

theorem factorArray_length [Nonempty ι] [Nonempty ρ] (A : Matrix ρ ι ℝ) (B C : Matrix ρ ρ ℝ)
    (hA : ∀ l i, 0 < A l i) (hB : ∀ l j, 0 < B l j) (hBd : IsUnit B.det) (hCd : IsUnit C.det) :
    lengthScore (arrayOutput (factorArray A B C))=Fintype.card ρ := by
  apply (lengthScore_upper (factorArray_program A B C hA hB)).antisymm
  have he (k : ρ) : degreeTwo (ι ⊕ ρ) (arrayOutput (factorArray A B C) k) =
      arrayOutput (factorArray A B C) k := by
    have hh : arrayOutput (factorArray A B C) k ∈ homogeneousSubmodule (ι ⊕ ρ) ℝ 2 :=
      arrayOutput_homogeneous _ _
    simp [degreeTwo,homogeneousComponent_of_mem hh]
  exact lengthScore_lower_of_independent_degreeTwo (arrayOutput_computable _)
    (by simp only [he]; exact factorArray_output_independent A B C hA hBd hCd)

end Family

#print axioms factorArray_length
#print axioms factorSlice_unit_det

end KruskalLength
