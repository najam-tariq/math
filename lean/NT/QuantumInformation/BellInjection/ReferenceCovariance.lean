import NT.QuantumInformation.BellInjection.ReferenceSupport
import NT.QuantumInformation.BellInjection.ReservoirFinalAllCuts
import NT.QuantumInformation.BellInjection.PhysicalVectorInterpolation

open Finset Matrix
open scoped Classical BigOperators Matrix Kronecker
namespace FastScramblers
noncomputable section
set_option linter.unusedSectionVars false

variable {P R A : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A]

lemma referenceTensor_apply (L : Matrix R P ℂ) (r : R) (p : P) (a b : A) :
    referenceTensor L A (r,a) (p,b)=if a=b then L r p else 0 := by
  simp only [referenceTensor,Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero]

lemma referenceTensor_sandwich_entry (L : Matrix R P ℂ) (M : Matrix (P×A) (P×A) ℂ)
    (r s : R) (a b : A) :
    (referenceTensor L A*M*(referenceTensor L A)ᴴ) (r,a) (s,b) =
      ∑ p : P,∑ q : P,L r p*M (p,a) (q,b)*star (L s q) := by
  rw [sandwich_entry_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ x : A,if a=x then ∑ q : P,L r p*M (p,x) (q,b)*star (L s q) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : a=x
      · simp only [hx,if_true,referenceTensor_apply,Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro q _
        have hs (y : A) : star (if b=y then L s q else 0) =
            if b=y then star (L s q) else 0 := by by_cases h : b=y <;> simp [h]
        simp only [Matrix.conjTranspose_apply,referenceTensor_apply,hs,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      · simp [referenceTensor_apply,hx]
    _ = _ := by simp

lemma traceOutRight_referenceTensor (L : Matrix R P ℂ) (M : Matrix (P×A) (P×A) ℂ) :
    traceOutRight (referenceTensor L A*M*(referenceTensor L A)ᴴ)=L*traceOutRight M*Lᴴ := by
  ext r s
  change (∑ a : A,(referenceTensor L A*M*(referenceTensor L A)ᴴ) (r,a) (s,a)) = _
  conv_rhs => rw [sandwich_entry_sum]
  simp only [referenceTensor_sandwich_entry,Matrix.conjTranspose_apply,traceOutRight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Finset.mul_sum,Finset.sum_mul]

lemma traceOutLeft_referenceTensor (L : Matrix R P ℂ) (hL : Lᴴ*L=1)
    (M : Matrix (P×A) (P×A) ℂ) :
    traceOutLeft (referenceTensor L A*M*(referenceTensor L A)ᴴ)=traceOutLeft M := by
  ext a b
  change (∑ r : R,(referenceTensor L A*M*(referenceTensor L A)ᴴ) (r,a) (r,b)) = ∑ p : P,M (p,a) (p,b)
  simp only [referenceTensor_sandwich_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  calc
    _ = ∑ q : P, (Lᴴ*L) q p*M (p,a) (q,b) := by
      apply Finset.sum_congr rfl
      intro q _
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp only [hL,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma withUniform_referenceTensor (L : Matrix R P ℂ) (σ : Matrix P P ℂ) :
    withUniform A (L*σ*Lᴴ)=referenceTensor L A*withUniform A σ*(referenceTensor L A)ᴴ := by
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [referenceTensor_sandwich_entry,withUniform_apply]
  simp only [withUniform_apply,sandwich_entry_sum,Matrix.conjTranspose_apply]
  by_cases h : a=b
  · simp only [h,if_true,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · simp [h]

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

lemma referenceSiteMarginal_referenceTensor (S : Finset I) (L : Matrix R P ℂ)
    (M : Matrix (P×(I→D)) (P×(I→D)) ℂ) :
    referenceSiteMarginal S (referenceTensor L (I→D)*M*(referenceTensor L (I→D))ᴴ) =
      referenceTensor L (CutSitesBasis D S)*referenceSiteMarginal S M*(referenceTensor L (CutSitesBasis D S))ᴴ := by
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [referenceTensor_sandwich_entry]
  change (∑ c : CutSitesBasis D Sᶜ,
      (referenceTensor L (I→D)*M*(referenceTensor L (I→D))ᴴ)
        (r,siteCutEquiv S D (a,c)) (s,siteCutEquiv S D (b,c))) =
    ∑ p : P,∑ q : P,L r p*
      (∑ c : CutSitesBasis D Sᶜ,M (p,siteCutEquiv S D (a,c)) (q,siteCutEquiv S D (b,c)))*star (L s q)
  simp only [referenceTensor_sandwich_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Finset.mul_sum,Finset.sum_mul]

variable (d : ℕ) [NeZero d] {n : ℕ} (m : ℕ) [NeZero m] (hdm : d=2*m)

lemma referencedPropagator_as_tensor (g t : ℝ) :
    referencedPropagator d (R:=R) (J:=Fin n) m g t =
      (1 : Matrix R R ℂ) ⊗ₖ NormedSpace.exp
        (evolutionScalar t • physicalHamiltonian d (J:=Fin n) m g) := by
  ext ⟨r,x⟩ ⟨s,y⟩
  simp only [referencedPropagator,Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
    Matrix.blockDiagonal_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]

lemma referenceTensor_intertwines_propagator (L : Matrix R P ℂ) (g t : ℝ) :
    referenceTensor L (PhysicalBasis d (Fin n) m)*referencedPropagator d m g t =
      referencedPropagator d m g t*referenceTensor L (PhysicalBasis d (Fin n) m) := by
  rw [referencedPropagator_as_tensor,referencedPropagator_as_tensor]
  unfold referenceTensor
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

lemma referenceTensor_intertwines_injection (L : Matrix R P ℂ) (ψ : P×Site d→ℂ)
    (χ : GlobalReservoirBasis d m n→ℂ) :
    referenceTensor L (PhysicalBasis d (Fin n) m) *ᵥ
      (reservoirInjection d m ψ *ᵥ χ) =
    reservoirInjection d m (referenceTensor L (Site d) *ᵥ ψ) *ᵥ χ := by
  rw [reservoirInjection_value,reservoirInjection_value]
  ext ⟨r,⟨⟨a,b⟩,u⟩⟩
  rw [referenceTensor_mulVec_apply]
  change (∑ p : P, L r p * (ψ (p,a)*χ (b,u))) =
    (referenceTensor L (Site d) *ᵥ ψ) (r,a)*χ (b,u)
  rw [referenceTensor_mulVec_apply,Finset.sum_mul]
  simp only [mul_assoc]

lemma referenceTensor_final_vector (L : Matrix R P ℂ) (ψ : P×Site d→ℂ)
    (χ : GlobalReservoirBasis d m n→ℂ) (g t : ℝ) :
    referenceTensor L (ScramblingSites n→Site d) *ᵥ
      ((pureReservoirOutput d m g t ψ *ᵥ χ) ∘ (referencePhysicalSiteArray d m hdm P).symm) =
    (pureReservoirOutput d m g t (referenceTensor L (Site d) *ᵥ ψ) *ᵥ χ) ∘
      (referencePhysicalSiteArray d m hdm R).symm := by
  have he : referenceTensor L (PhysicalBasis d (Fin n) m) *ᵥ (pureReservoirOutput d m g t ψ *ᵥ χ) =
      pureReservoirOutput d m g t (referenceTensor L (Site d) *ᵥ ψ) *ᵥ χ := by
    simp only [pureReservoirOutput]
    rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,
      referenceTensor_intertwines_propagator,Matrix.mul_assoc,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,referenceTensor_intertwines_injection,Matrix.mulVec_mulVec]
  ext ⟨r,a⟩
  rw [referenceTensor_mulVec_apply]
  change (∑ p : P,L r p*(pureReservoirOutput d m g t ψ *ᵥ χ)
    (p,(physicalSiteArray d m hdm).symm a)) = _
  rw [← referenceTensor_mulVec_apply,he]
  rfl

variable [Nonempty P] [Nonempty R]

theorem finalPhysicalDensity_referenceTensor (L : Matrix R P ℂ)
    (ψ : ComplexUnitSphere (P×Site d)) (φ : ComplexUnitSphere (R×Site d))
    (hφ : referenceTensor L (Site d) *ᵥ sphereCoordinates _ ψ=sphereCoordinates _ φ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) (g t : ℝ) :
    finalPhysicalDensity d m hdm g t φ ξ =
      referenceTensor L (ScramblingSites n→Site d)*finalPhysicalDensity d m hdm g t ψ ξ*
        (referenceTensor L (ScramblingSites n→Site d))ᴴ := by
  unfold finalPhysicalDensity
  rw [← outer_output,referenceTensor_final_vector,hφ]

#print axioms finalPhysicalDensity_referenceTensor
#print axioms traceOutLeft_referenceTensor
#print axioms referenceSiteMarginal_referenceTensor

end
end FastScramblers
