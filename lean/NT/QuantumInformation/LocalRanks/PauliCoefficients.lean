import NT.QuantumInformation.LocalRanks.PauliFrame
import NT.QuantumInformation.LocalRanks.TraceGeometry

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Fintype J]

/-- Isometric insertion with fixed first coordinate. -/
def firstInsertion (i : A) : Matrix (A×D) D ℂ :=
  (1:Matrix (A×D) (A×D) ℂ).submatrix id (fun d => (i,d))

lemma firstInsertion_gram (i : A) : (firstInsertion (D:=D) i)ᴴ*firstInsertion (D:=D) i=1 := by
  let e : D ↪ A×D := ⟨(fun d => (i,d)),fun _ _ h => congrArg Prod.snd h⟩
  unfold firstInsertion
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  change (1:Matrix (A×D) (A×D) ℂ).submatrix e (Equiv.refl _) *
    (1:Matrix (A×D) (A×D) ℂ).submatrix (Equiv.refl _) e=1
  rw [Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_one_embedding]

lemma firstInsertion_compress (i : A) (M : Matrix (A×D) (A×D) ℂ) :
    (firstInsertion i)ᴴ*M*firstInsertion i =
      M.submatrix (fun d : D => (i,d)) (fun d : D => (i,d)) := by
  let f := fun d : D => (i,d)
  let e := Equiv.refl (A×D)
  unfold firstInsertion
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  change (1:Matrix (A×D) (A×D) ℂ).submatrix f e *
    M.submatrix e e * (1:Matrix (A×D) (A×D) ℂ).submatrix e f=M.submatrix f f
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.mul_one]

lemma compression_opNorm_le {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (U : Matrix A D ℂ) (hU : Uᴴ*U=1) (M : Matrix A A ℂ) :
    ‖Uᴴ*M*U‖≤‖M‖ := by
  have h := opNorm_of_gram U hU
  have h' : ‖Uᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc
    _ ≤ (‖Uᴴ‖*‖M‖)*‖U‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*‖M‖)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right h' (norm_nonneg _)) h (norm_nonneg _) (by positivity)
    _ = _ := by ring

def normalizedTraceFirst (M : Matrix (A×D) (A×D) ℂ) : Matrix D D ℂ :=
  (Fintype.card A:ℂ)⁻¹ • ∑ i : A,M.submatrix (fun d : D => (i,d)) (fun d : D => (i,d))

theorem normalizedTraceFirst_norm_le (M : Matrix (A×D) (A×D) ℂ) :
    ‖normalizedTraceFirst M‖≤‖M‖ := by
  have hn : 0<(Fintype.card A:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold normalizedTraceFirst
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)).trans ?_
  calc
    _ ≤ (Fintype.card A:ℝ)⁻¹*∑ _i : A,‖M‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      apply Finset.sum_le_sum
      intro i _
      rw [← firstInsertion_compress]
      exact compression_opNorm_le _ (firstInsertion_gram i) M
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

def pauliCoefficient (S : Matrix A A ℂ) (M : Matrix (A×D) (A×D) ℂ) : Matrix D D ℂ :=
  normalizedTraceFirst ((S ⊗ₖ (1:Matrix D D ℂ))*M)

theorem pauliCoefficient_apply (S : Matrix A A ℂ) (M : Matrix (A×D) (A×D) ℂ) (a b : D) :
    pauliCoefficient S M a b =
    (Fintype.card A:ℂ)⁻¹ * ∑ i : A,∑ j : A,S i j*M (j,a) (i,b) := by
  unfold pauliCoefficient normalizedTraceFirst
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem pauliCoefficient_norm_le (S : Matrix A A ℂ) (hS : Sᴴ*S=1)
    (M : Matrix (A×D) (A×D) ℂ) : ‖pauliCoefficient S M‖≤‖M‖ := by
  have hg : (S ⊗ₖ (1:Matrix D D ℂ))ᴴ*(S ⊗ₖ (1:Matrix D D ℂ))=1 := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hS,
      Matrix.one_mul,Matrix.one_kronecker_one]
  unfold pauliCoefficient
  refine (normalizedTraceFirst_norm_le _).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (opNorm_of_gram _ hg) (norm_nonneg M))

theorem pauliCoefficient_hermitian (S : Matrix A A ℂ) (hS : Sᴴ=S)
    (M : Matrix (A×D) (A×D) ℂ) (hM : Mᴴ=M) : (pauliCoefficient S M)ᴴ=pauliCoefficient S M := by
  ext a b
  rw [Matrix.conjTranspose_apply,pauliCoefficient_apply,pauliCoefficient_apply]
  have hs (i j : A) : star (S i j)=S j i := congrArg (fun X : Matrix A A ℂ => X j i) hS
  have hm (i j : A×D) : star (M i j)=M j i := congrArg (fun X : Matrix (A×D) (A×D) ℂ => X j i) hM
  simp only [StarMul.star_mul,star_inv₀,star_natCast,star_sum,hs,hm]
  rw [mul_comm, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Reconstruct the complete tensor matrix, including the identity
component, using the actual normalized partial traces. -/
theorem pauli_reconstruction (P : PauliFrame A J) (M : Matrix (A×D) (A×D) ℂ) :
    (∑ j, P.basis j ⊗ₖ pauliCoefficient (P.basis j) M)=M := by
  ext ⟨k,a⟩ ⟨l,b⟩
  have hn : (Fintype.card A:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card A:ℂ)⁻¹*
        ∑ i : A,∑ j : A,(∑ u : J,P.basis u k l*P.basis u i j)*M (j,a) (i,b) := by
      simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,pauliCoefficient_apply,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      simp only [P.completeness,ite_mul,zero_mul]
      have hterm (i j : A) : (if k=j ∧ l=i then (Fintype.card A:ℂ)*M (j,a) (i,b) else 0) =
          if l=i then if k=j then (Fintype.card A:ℂ)*M (j,a) (i,b) else 0 else 0 := by
        by_cases hi : l=i <;> by_cases hj : k=j <;> simp [hi,hj]
      simp only [hterm,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,
        if_true,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

#print axioms normalizedTraceFirst_norm_le
#print axioms pauliCoefficient_hermitian
#print axioms pauli_reconstruction
end
end SeparableVolume
