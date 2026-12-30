import NT.QuantumInformation.LocalRanks.HaarUnitary
import NT.QuantumInformation.LocalRanks.SeparableDistance
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def permU (σ : Equiv.Perm J) : MatU J :=
  ⟨σ.permMatrix ℂ,Matrix.mem_unitaryGroup_iff.mpr (by
    change σ.permMatrix ℂ*(σ.permMatrix ℂ)ᴴ=1
    rw [Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one])⟩

lemma col_mul_permutation (A : Matrix I J ℂ) (σ : Equiv.Perm J) (j : J) :
    (A*σ.permMatrix ℂ).col j=A.col (σ.symm j) := by
  funext i
  change ((A i) ᵥ* σ.permMatrix ℂ) j=A i (σ.symm j)
  rw [Matrix.vecMul_permMatrix]
  rfl

def rankEffect (A : Matrix I J ℂ) (j : J) : Matrix I I ℂ :=
  Matrix.vecMulVec (A.col j) (star (A.col j))

theorem diagonal_sandwich_expand (A : Matrix I J ℂ) (w : J→ℝ) :
    A*Matrix.diagonal (fun j => (w j:ℂ))*Aᴴ=∑ j,w j • rankEffect A j := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul,rankEffect,Matrix.vecMulVec_apply,Matrix.col_apply,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  change A x j*(w j:ℂ)*star (A y j)=(w j:ℂ)*(A x j*star (A y j))
  ring

def matrixProbe (M W : Matrix I I ℂ) : ℝ := (M*W).trace.re

def probeLinear (M : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun := matrixProbe M
  map_add' x y := by simp only [matrixProbe,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' r x := by
    simp only [matrixProbe,Matrix.mul_smul,Matrix.trace_smul,RingHom.id_apply]
    exact RCLike.smul_re (K:=ℂ) r _

lemma continuous_rankProbe (E : Matrix I J ℂ) (M : Matrix I I ℂ) (j : J) :
    Continuous (fun U : MatU J => matrixProbe M (rankEffect (E*(U:Matrix J J ℂ)) j)) := by
  have hE : Continuous (fun U : MatU J => E*(U:Matrix J J ℂ)) :=
    continuous_const.matrix_mul continuous_subtype_val
  apply Complex.continuous_re.comp
  apply Continuous.matrix_trace
  apply continuous_const.matrix_mul
  apply continuous_matrix
  intro x y
  exact (hE.matrix_elem x j).mul (hE.matrix_elem y j).star

lemma haar_rankProbe_integral_same (E : Matrix I J ℂ) (M : Matrix I I ℂ) (i j : J) :
    ∫ U : MatU J,matrixProbe M (rankEffect (E*(U:Matrix J J ℂ)) i) ∂unitaryHaar J =
    ∫ U : MatU J,matrixProbe M (rankEffect (E*(U:Matrix J J ℂ)) j) ∂unitaryHaar J := by
  let σ := Equiv.swap i j
  let V := permU σ
  have hp : σ.symm i=j := by simp [σ,Equiv.swap_apply_left]
  let f := fun U : MatU J => matrixProbe M (rankEffect (E*(U:Matrix J J ℂ)) i)
  have hval (U : MatU J) : f (U*V)=matrixProbe M (rankEffect (E*(U:Matrix J J ℂ)) j) := by
    have h : ((E*((U:Matrix J J ℂ)*σ.permMatrix ℂ)).col i) =
        (E*(U:Matrix J J ℂ)).col j := by
      rw [← Matrix.mul_assoc,col_mul_permutation,hp]
    exact congrArg (fun v : I→ℂ => matrixProbe M (Matrix.vecMulVec v (star v))) h
  have he := integral_mul_right_eq_self (μ:=unitaryHaar J) f V
  simp_rw [hval] at he
  exact he.symm

/-- Exact zero mean against every fixed linear matrix test, using only
permutation symmetry of the actual Haar group and trace-zero weights. -/
theorem haar_centered_diagonal_mean [Nonempty J] (E : Matrix I J ℂ) (M : Matrix I I ℂ)
    (w : J→ℝ) (hw : ∑ j,w j=0) :
    (∫ U : MatU J,matrixProbe M
      ((E*(U:Matrix J J ℂ))*Matrix.diagonal (fun j => (w j:ℂ))*(E*(U:Matrix J J ℂ))ᴴ)
      ∂unitaryHaar J)=0 := by
  let f (j : J) (U : MatU J) := matrixProbe M (rankEffect (E*(U:Matrix J J ℂ)) j)
  have he (U : MatU J) : matrixProbe M
      ((E*(U:Matrix J J ℂ))*Matrix.diagonal (fun j => (w j:ℂ))*(E*(U:Matrix J J ℂ))ᴴ) =
        ∑ j,w j*f j U := by
    rw [diagonal_sandwich_expand]
    change probeLinear M (∑ j,w j • rankEffect (E*(U:Matrix J J ℂ)) j)=_
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  simp_rw [he]
  rw [integral_finset_sum]
  · simp only [integral_const_mul]
    let j₀ := Classical.choice ‹Nonempty J›
    have hi (j : J) : ∫ U,f j U ∂unitaryHaar J = ∫ U,f j₀ U ∂unitaryHaar J :=
      haar_rankProbe_integral_same E M j j₀
    simp_rw [hi,← Finset.sum_mul,hw,zero_mul]
  · intro j _
    exact ((continuous_rankProbe E M j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul (w j)

#print axioms haar_rankProbe_integral_same
#print axioms haar_centered_diagonal_mean
end
end SeparableVolume
