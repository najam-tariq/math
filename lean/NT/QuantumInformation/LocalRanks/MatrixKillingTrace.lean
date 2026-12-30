import NT.QuantumInformation.LocalRanks.TraceGeometry
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Basis

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace SeparableVolume
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def matrixTable : ((I×I)→ℂ) ≃ₗ[ℂ] Matrix I I ℂ where
  toFun f i j := f (i,j)
  invFun M p := M p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matrixUnitBasis : Module.Basis (I×I) ℂ (Matrix I I ℂ) :=
  (Pi.basisFun ℂ (I×I)).map matrixTable

private theorem matrixUnitBasis_apply (p : I×I) :
    matrixUnitBasis p=Matrix.single p.1 p.2 1 := by
  rcases p with ⟨a,b⟩
  ext i j
  simp [matrixUnitBasis,matrixTable,Pi.basisFun_apply,Pi.single_apply,Matrix.single,
    Prod.mk.injEq,eq_comm]

omit [DecidableEq I] in
private theorem matrixUnitBasis_repr (A : Matrix I I ℂ) (p : I×I) :
    matrixUnitBasis.repr A p=A p.1 p.2 := by
  simp [matrixUnitBasis,matrixTable,Pi.basisFun_repr]

theorem trace_linearMap_matrixUnits (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) :
    LinearMap.trace ℂ _ F =
      ∑ p : I×I, F (Matrix.single p.1 p.2 1) p.1 p.2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ matrixUnitBasis]
  unfold Matrix.trace Matrix.diag
  apply sum_congr rfl
  intro p _
  rw [LinearMap.toMatrix_apply,matrixUnitBasis_repr,matrixUnitBasis_apply]

def matrixAd (X : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  LinearMap.mulLeft ℂ X-LinearMap.mulRight ℂ X

private theorem matrixAd_apply (X A : Matrix I I ℂ) : matrixAd X A=X*A-A*X := rfl

private theorem sandwich_single_diag (X Y : Matrix I I ℂ) (i j : I) :
    ((X * Matrix.single i j (1:ℂ) : Matrix I I ℂ) * Y) i j=X i i*Y j j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1:ℂ) i j i k hk X]
    exact zero_mul _
  · simp

private theorem matrixAd_comp_single (X Y : Matrix I I ℂ) (i j : I) :
    (matrixAd X (matrixAd Y (Matrix.single i j 1))) i j =
      (X*Y) i i+(Y*X) j j-X i i*Y j j-Y i i*X j j := by
  simp only [matrixAd_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
  rw [←Matrix.mul_assoc X Y,←Matrix.mul_assoc X (Matrix.single i j 1) Y,
    Matrix.mul_assoc (Matrix.single i j 1) Y,Matrix.mul_single_apply_same,
    Matrix.single_mul_apply_same,sandwich_single_diag,sandwich_single_diag]
  ring

/-- The commutator trace in the actual complex matrix algebra, the
algebraic Killing-form identity used on the traceless tangent part. -/
theorem matrixAd_trace_formula (X Y : Matrix I I ℂ) :
    LinearMap.trace ℂ _ (matrixAd X ∘ₗ matrixAd Y) =
      2*(Fintype.card I:ℂ)*(X*Y).trace-2*X.trace*Y.trace := by
  rw [trace_linearMap_matrixUnits,Fintype.sum_prod_type]
  simp_rw [LinearMap.comp_apply,matrixAd_comp_single,sum_sub_distrib,sum_add_distrib]
  have h₁ : (∑ i : I, ∑ _j : I, (X*Y) i i)=(Fintype.card I:ℂ)*(X*Y).trace := by
    simp only [sum_const,card_univ,nsmul_eq_mul,Matrix.trace,Matrix.diag,←mul_sum]
  have h₂ : (∑ _i : I, ∑ j : I, (Y*X) j j)=(Fintype.card I:ℂ)*(Y*X).trace := by
    simp only [sum_const,card_univ,nsmul_eq_mul,Matrix.trace,Matrix.diag]
  have h₃ : (∑ i : I, ∑ j : I, X i i*Y j j)=X.trace*Y.trace := by
    simp only [←mul_sum,←sum_mul,Matrix.trace,Matrix.diag]
  have h₄ : (∑ i : I, ∑ j : I, Y i i*X j j)=Y.trace*X.trace := by
    simp only [←mul_sum,←sum_mul,Matrix.trace,Matrix.diag]
  rw [h₁,h₂,h₃,h₄,Matrix.trace_mul_comm Y X]
  ring

theorem trace_adjoint_mul_re (X : Matrix I I ℂ) : (Xᴴ*X).trace.re=hs X^2 := by
  rw [hs_sq]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The ambient commutator trace at a traceless skew-Hermitian
direction has the sign and dimension factor required by curvature.
Identifying it with the real tangent trace and proving the geometric
entropy estimate are separate steps. -/
theorem matrixAd_trace_skew_traceless (X : Matrix I I ℂ)
    (hskew : Xᴴ= -X) (htr : X.trace=0) :
    (LinearMap.trace ℂ _ (matrixAd X ∘ₗ matrixAd X)).re =
      -2*(Fintype.card I:ℝ)*hs X^2 := by
  have h := trace_adjoint_mul_re X
  rw [hskew,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re] at h
  have he : (X*X).trace.re= -(hs X^2) := by linarith only [h]
  rw [matrixAd_trace_formula X X,htr]
  simp [Complex.mul_re,he]

#print axioms matrixAd_trace_formula
#print axioms matrixAd_trace_skew_traceless

end
end SeparableVolume
