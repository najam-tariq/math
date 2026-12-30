/- Frozen reference for family 015. Keep separate from the candidate import graph. -/
import NT.AlgebraicComplexity.MultiplicationLength.Statement

namespace KruskalLength

open MvPolynomial
open scoped BigOperators

abbrev FixedVars := Fin 6 ⊕ Fin 2
abbrev FixedPoly := Poly FixedVars

def fixedLeft (i : Fin 6) : ℝ := (i.val : ℝ)+1
def fixedRight (j : Fin 2) : ℝ := (j.val : ℝ)+1

/-- The archived Vandermonde specialization, with B=C=[[1,1],[1,2]]. -/
def fixedArray (i : Fin 6) (j k : Fin 2) : ℝ :=
  1+fixedLeft i*fixedRight j*fixedRight k

def fixedRestriction : Fin 2 → Fin 6 → ℝ :=
  ![![1,-2,1,0,0,0], ![0,0,0,1,-2,1]]

theorem fixedArray_pos (i : Fin 6) (j k : Fin 2) : 0 < fixedArray i j k := by
  unfold fixedArray fixedLeft fixedRight
  positivity

/-- Each first-mode slice is already invertible; the obstruction is the
linear dependence between slices, rather than any zero slice. -/
def fixedSlice (i : Fin 6) : Matrix (Fin 2) (Fin 2) ℝ := fun k j => fixedArray i j k

theorem fixedSlice_det (i : Fin 6) : (fixedSlice i).det=fixedLeft i := by
  rw [Matrix.det_fin_two]
  norm_num [fixedSlice,fixedArray,fixedRight]
  ring

theorem fixedSlice_isUnit_det (i : Fin 6) : IsUnit (fixedSlice i).det := by
  rw [fixedSlice_det]
  exact isUnit_iff_ne_zero.mpr (by unfold fixedLeft; positivity)

theorem fixedRestriction_full_rank : LinearIndependent ℝ fixedRestriction := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  have h' : f 0 • fixedRestriction 0+f 1 • fixedRestriction 1=0 := by
    simpa only [Fin.sum_univ_two] using h
  intro i
  fin_cases i
  · have h0 := congrFun h' (0:Fin 6)
    change f 0*1+f 1*0=0 at h0
    simpa using h0
  · have h3 := congrFun h' (3:Fin 6)
    change f 0*0+f 1*1=0 at h3
    simpa using h3

theorem fixedCompression_zero : compress fixedArray fixedRestriction=0 := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [compress,Fin.sum_univ_succ,fixedArray,fixedLeft,fixedRight,fixedRestriction]

theorem fixedCompression_minimum : restrictionLength (μ := Fin 2) fixedArray=0 :=
  restrictionLength_eq_zero_of_compress_zero fixedRestriction_full_rank fixedCompression_zero

noncomputable def modeForm {ι : Type*} [Fintype ι] (e : ι → FixedVars) (s : ι → ℝ) :
    FixedPoly := ∑ i, s i • X (e i)

theorem modeForm_mem {ι : Type*} [Fintype ι] (e : ι → FixedVars) (s : ι → ℝ)
    (registers : List FixedPoly) : modeForm e s ∈ workspace registers :=
  (workspace registers).sum_mem fun i _ => (workspace registers).smul_mem _ (input_mem _ (e i))

theorem modeForm_active {ι : Type*} [Fintype ι] {e : ι → FixedVars} (he : Function.Injective e)
    (s : ι → ℝ) {i : ι} (hi : s i ≠ 0) (c : ℝ) : modeForm e s ≠ C c := by
  classical
  intro h
  have hzero := congrArg (eval (0 : FixedVars → ℝ)) h
  have hc : c=0 := by simpa [modeForm,smul_eq_C_mul] using hzero.symm
  have hv := congrArg (eval (fun v => if v=e i then (1:ℝ) else 0)) h
  have hv' : (∑ j, if e j=e i then s j else 0)=0 := by
    simpa [modeForm,smul_eq_C_mul,hc] using hv
  rw [Finset.sum_eq_single i] at hv'
  · exact hi (by simpa using hv')
  · intro j _ hj
    simp [show e j ≠ e i from fun h => hj (he h)]
  · simp

noncomputable def firstProduct : FixedPoly :=
  modeForm Sum.inl (fun _ : Fin 6 => 1) * modeForm Sum.inr (fun _ : Fin 2 => 1)

noncomputable def secondProduct : FixedPoly :=
  modeForm Sum.inl fixedLeft * modeForm Sum.inr fixedRight

private theorem modeForm_pair (s : Fin 6 → ℝ) (t : Fin 2 → ℝ) :
    modeForm Sum.inl s * modeForm Sum.inr t =
      ∑ i, ∑ j, (s i*t j) • (X (.inl i)*X (.inr j) : FixedPoly) := by
  unfold modeForm
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_C_mul,map_mul]
  ring

theorem fixedArrayOutput_products (k : Fin 2) :
    arrayOutput fixedArray k = firstProduct+fixedRight k • secondProduct := by
  rw [firstProduct,secondProduct,modeForm_pair,modeForm_pair]
  simp only [one_mul,one_smul,Finset.smul_sum,smul_smul,
    ← Finset.sum_add_distrib,arrayOutput,fixedArray]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [add_smul,one_smul]
  congr 2
  ring

theorem fixedArrayOutput_two_registers : CanCompute (arrayOutput fixedArray) 2 := by
  let s : List FixedPoly := [secondProduct,firstProduct]
  refine ⟨s,?_,rfl,?_⟩
  · have hL (i : Fin 6) : fixedLeft i ≠ 0 := by unfold fixedLeft; positivity
    have hR (i : Fin 2) : fixedRight i ≠ 0 := by unfold fixedRight; positivity
    have h0 : ActiveRun FixedVars [firstProduct] := by
      apply ActiveRun.mul ActiveRun.none (modeForm_mem _ _ _) (modeForm_mem _ _ _)
      · exact modeForm_active Sum.inl_injective _ (i := (0:Fin 6)) one_ne_zero
      · exact modeForm_active Sum.inr_injective _ (i := (0:Fin 2)) one_ne_zero
    exact ActiveRun.mul h0 (modeForm_mem _ _ _) (modeForm_mem _ _ _)
      (modeForm_active Sum.inl_injective _ (hL 0))
      (modeForm_active Sum.inr_injective _ (hR 0))
  · intro k
    rw [fixedArrayOutput_products]
    exact (workspace s).add_mem (register_mem (by simp [s]))
      ((workspace s).smul_mem _ (register_mem (by simp [s])))

private theorem fixedArrayOutput_homogeneous (k : Fin 2) :
    (arrayOutput fixedArray k).IsHomogeneous 2 := by
  unfold arrayOutput
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).C_mul _

private def fixedSample (j : Fin 2) : FixedVars → ℝ :=
  Sum.elim (fun i => if i=0 then 1 else 0) (fun k => if k=j then 1 else 0)

private theorem fixedSample_eval (j k : Fin 2) :
    eval (fixedSample j) (arrayOutput fixedArray k)=fixedArray 0 j k := by
  simp only [arrayOutput,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_X,
    fixedSample,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem fixedArrayOutput_independent : LinearIndependent ℝ (arrayOutput fixedArray) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  have hEval (j : Fin 2) : ∑ k, f k*fixedArray 0 j k=0 := by
    have he := congrArg (eval (fixedSample j)) h
    simpa only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,fixedSample_eval] using he
  have h₀ := hEval 0
  have h₁ := hEval 1
  norm_num [Fin.sum_univ_two,fixedArray,fixedLeft,fixedRight] at h₀ h₁
  intro i
  fin_cases i
  · change f 0=0
    linarith
  · change f 1=0
    linarith

theorem fixedLength_exact : lengthScore (arrayOutput fixedArray)=2 := by
  apply (lengthScore_upper fixedArrayOutput_two_registers).antisymm
  have hQ (k : Fin 2) : degreeTwo FixedVars (arrayOutput fixedArray k)=arrayOutput fixedArray k := by
    have hh : arrayOutput fixedArray k ∈ homogeneousSubmodule FixedVars ℝ 2 :=
      fixedArrayOutput_homogeneous k
    simp [degreeTwo,homogeneousComponent_of_mem hh]
  have hI : LinearIndependent ℝ (fun k => degreeTwo FixedVars (arrayOutput fixedArray k)) := by
    simpa only [hQ] using fixedArrayOutput_independent
  exact lengthScore_lower_of_independent_degreeTwo (arrayOutput_computable fixedArray) hI

/-- The archived nonzero r=2 specialization already negates the exact
printed inequality: its length is 2 and the proposed bound is 4. -/
theorem printedConjecture_false : ¬ PrintedConjecture := by
  intro h
  have he := h 6 2 2 2 (by decide) (by decide) (by decide) (by decide) fixedArray
  rw [fixedCompression_minimum,fixedLength_exact] at he
  norm_num at he

#print axioms fixedLength_exact
#print axioms fixedSlice_isUnit_det
#print axioms fixedCompression_minimum
#print axioms printedConjecture_false

end KruskalLength
