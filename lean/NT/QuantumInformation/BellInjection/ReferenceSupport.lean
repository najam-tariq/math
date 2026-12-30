import NT.QuantumInformation.BellInjection.ReferenceIsometryTraceNorm
import NT.QuantumInformation.BellInjection.HaarTraceLipschitz
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Kronecker
namespace FastScramblers
noncomputable section
set_option linter.unusedSectionVars false

variable {P R A : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A]

/-- Act on the reference while leaving every other coordinate fixed. -/
def referenceTensor (L : Matrix R P ℂ) (A : Type*) [DecidableEq A] :
    Matrix (R×A) (P×A) ℂ := L ⊗ₖ (1:Matrix A A ℂ)

theorem referenceTensor_gram (L : Matrix R P ℂ) (hL : Lᴴ*L=1) :
    (referenceTensor L A)ᴴ*referenceTensor L A=1 := by
  unfold referenceTensor
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,hL,Matrix.one_kronecker_one]

lemma referenceTensor_mulVec_apply (L : Matrix R P ℂ) (ψ : P×A→ℂ) (r : R) (a : A) :
    (referenceTensor L A *ᵥ ψ) (r,a) = ∑ p : P,L r p*ψ (p,a) := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [referenceTensor,Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem referenceTensor_mulVec_norm (L : Matrix R P ℂ) (hL : Lᴴ*L=1) (ψ : P×A→ℂ) :
    euclideanSize (referenceTensor L A *ᵥ ψ)=euclideanSize ψ :=
  euclideanSize_mulVec_of_gram _ (referenceTensor_gram L hL) _

/-- A one-hot matrix for a finite embedding has orthonormal columns. -/
def basisEmbeddingMatrix (e : P ↪ R) : Matrix R P ℂ := fun i j => if i=e j then 1 else 0

theorem basisEmbeddingMatrix_gram (e : P ↪ R) :
    (basisEmbeddingMatrix e)ᴴ*basisEmbeddingMatrix e=1 := by
  have h : basisEmbeddingMatrix e=(1:Matrix R R ℂ).submatrix id e := by
    ext i j
    rfl
  rw [h,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  change (1 : Matrix R R ℂ).submatrix e (Equiv.refl R) *
    (1 : Matrix R R ℂ).submatrix (Equiv.refl R) e=1
  rw [Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_one_embedding]

/-- Matrix rank support, implemented directly by the eigenbasis of
M M†. Coordinates outside the positive support are zero rows of
U† M. This avoids presupposing Schmidt decomposition. -/
theorem reference_matrix_compress (M : Matrix R A ℂ) :
    ∃ k : ℕ,k≤Fintype.card A ∧ ∃ (L : Matrix R (Fin k) ℂ) (C : Matrix (Fin k) A ℂ),
      Lᴴ*L=1 ∧ L*C=M := by
  classical
  let N := M*Mᴴ
  have hN : N.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  let U := (hN.eigenvectorUnitary : Matrix R R ℂ)
  let K := {i : R // hN.eigenvalues i≠0}
  let k := Fintype.card K
  let e₀ : Fin k ≃ K := (Fintype.equivFin K).symm
  let e : Fin k ↪ R := e₀.toEmbedding.trans (Function.Embedding.subtype _)
  let W := Uᴴ*M
  let L := U.submatrix id e
  let C := W.submatrix e id
  have hU₁ : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have hU₂ : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have hdiag : W*Wᴴ=Matrix.diagonal (fun i => (hN.eigenvalues i:ℂ)) := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = Uᴴ*(M*Mᴴ)*U := by simp only [Matrix.mul_assoc]
      _ = _ := by
        simpa only [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,Function.comp_apply] using
          hN.conjStarAlgAut_star_eigenvectorUnitary
  have hzero (i : R) (hi : hN.eigenvalues i=0) (a : A) : W i a=0 := by
    have he := congrArg (fun P : Matrix R R ℂ => P i i) hdiag
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,
      Complex.star_def,Complex.mul_conj,hi,Complex.ofReal_zero] at he
    rw [← Complex.ofReal_sum] at he
    have hs : (∑ b,Complex.normSq (W i b))=0 := by exact_mod_cast he
    have hl := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => Complex.normSq_nonneg (W i b))
      (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp
      (le_antisymm (hl.trans_eq hs) (Complex.normSq_nonneg _))
  refine ⟨k,?_,L,C,?_,?_⟩
  · have h := hN.rank_eq_card_non_zero_eigs
    change N.rank=k at h
    rw [← h]
    exact (Matrix.rank_mul_le_left M Mᴴ).trans (Matrix.rank_le_card_width M)
  · unfold L
    rw [Matrix.conjTranspose_submatrix]
    change Uᴴ.submatrix e (Equiv.refl R) * U.submatrix (Equiv.refl R) e=1
    rw [Matrix.submatrix_mul_equiv,hU₁,Matrix.submatrix_one_embedding]
  · have hUW : U*W=M := by
      unfold W
      rw [← Matrix.mul_assoc,hU₂,Matrix.one_mul]
    rw [← hUW]
    ext i j
    simp only [L,C,Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
    calc
      (∑ l : Fin k,U i (e l)*W (e l) j) =
          ∑ l : K,U i l.1*W l.1 j := e₀.sum_comp (fun l => U i l.1*W l.1 j)
      _ = ∑ l : R with hN.eigenvalues l≠0,U i l*W l j :=
        by rw [← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hl' : hN.eigenvalues l=0 := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hl
        rw [hzero l hl' j,mul_zero]

/-- Keep the same nonzero support in two references: the given one
and one with just the input site's dimension. Both maps are
rectangular isometries, including when the given reference is
smaller than the site. -/
theorem reference_support_compression (ψ : R×A→ℂ) (hψ : euclideanSize ψ=1) :
    ∃ (k : ℕ) (L : Matrix R (Fin k) ℂ) (J : Matrix A (Fin k) ℂ) (φ : Fin k×A→ℂ),
      Lᴴ*L=1 ∧ Jᴴ*J=1 ∧ euclideanSize φ=1 ∧ referenceTensor L A *ᵥ φ=ψ := by
  let M : Matrix R A ℂ := fun i j => ψ (i,j)
  obtain ⟨k,hk,L,C,hL,hLC⟩ := reference_matrix_compress M
  have hk' : Fintype.card (Fin k)≤Fintype.card A := by simpa only [Fintype.card_fin] using hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk'
  let φ : Fin k×A→ℂ := fun p => C p.1 p.2
  have he : referenceTensor L A *ᵥ φ=ψ := by
    ext ⟨r,a⟩
    rw [referenceTensor_mulVec_apply]
    exact congrArg (fun P : Matrix R A ℂ => P r a) hLC
  have hφ := referenceTensor_mulVec_norm L hL φ
  rw [he,hψ] at hφ
  exact ⟨k,L,basisEmbeddingMatrix e,φ,hL,basisEmbeddingMatrix_gram e,hφ.symm,he⟩

#print axioms reference_matrix_compress
#print axioms reference_support_compression

end
end FastScramblers
