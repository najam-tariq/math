import NT.QuantumInformation.BellInjection.PureReservoirIsometry

open Finset Matrix
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {R X : Type*} [Fintype R] [DecidableEq R] [Fintype X]

def referenceLift (W : Matrix X X ℂ) : Matrix (R×X) (R×X) ℂ :=
  (Matrix.blockDiagonal (fun _ : R => W)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

lemma referenceLift_apply (W : Matrix X X ℂ) (a b : R×X) :
    referenceLift W a b=if a.1=b.1 then W a.2 b.2 else 0 := rfl

lemma referenceLift_conjTranspose (W : Matrix X X ℂ) :
    (referenceLift (R := R) W)ᴴ=referenceLift Wᴴ := by
  unfold referenceLift
  rw [Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]

def referenceSliceMatrix (M : Matrix (R×X) (R×X) ℂ) (r s : R) : Matrix X X ℂ :=
  fun a b => M (r,a) (s,b)

lemma referenceLift_left_entry (W : Matrix X X ℂ) (M : Matrix (R×X) (R×X) ℂ)
    (a b : R×X) :
    (referenceLift W*M : Matrix (R×X) (R×X) ℂ) a b=
      (W*referenceSliceMatrix M a.1 b.1 : Matrix X X ℂ) a.2 b.2 := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  have he (r : R) : (∑ z : X, referenceLift W a (r,z)*M (r,z) b)=
      if a.1=r then ∑ z : X,W a.2 z*M (r,z) b else 0 := by
    by_cases h : a.1=r <;> simp [referenceLift_apply,h]
  simp_rw [he,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

lemma referenceLift_sandwich_slice (W Q : Matrix X X ℂ) (M : Matrix (R×X) (R×X) ℂ)
    (r s : R) :
    referenceSliceMatrix (referenceLift W*M*referenceLift Q) r s=
      W*referenceSliceMatrix M r s*Q := by
  ext a b
  unfold referenceSliceMatrix
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  have he (v : R) :
      (∑ z : X, (referenceLift W*M : Matrix (R×X) (R×X) ℂ) (r,a) (v,z)*
        referenceLift Q (v,z) (s,b)) =
      if v=s then ∑ z : X,(W*referenceSliceMatrix M r v : Matrix X X ℂ) a z*Q z b else 0 := by
    by_cases h : v=s <;> simp [referenceLift_apply,referenceLift_left_entry,h]
  simp_rw [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

lemma averageIsometryOutput_mul {Q : Type*} [Fintype Q] (W : Matrix X X ℂ) (V : Matrix X Q ℂ) :
    averageIsometryOutput (W*V)=W*averageIsometryOutput V*Wᴴ := by
  unfold averageIsometryOutput
  rw [Matrix.conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]

variable (d : ℕ) [NeZero d] {J : Type*} [Fintype J]

/-- The average isometry output is the very same mixed evolution
already used to prove the cut operator and purity bounds, including
every off-diagonal matrix element of the reference. -/
theorem pureReservoirOutput_average_slice (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (r s : R) :
    referenceSliceMatrix (averageIsometryOutput (pureReservoirOutput d (J := J) m g t ψ)) r s =
      physicalMixedEvolution d (J := J) m g t (referenceSlice d (outer ψ ψ) r s) := by
  unfold pureReservoirOutput
  rw [averageIsometryOutput_mul]
  let W := NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g)
  have he : referencedPropagator d (J := J) (R := R) m g t=referenceLift W := rfl
  rw [he,referenceLift_conjTranspose,referenceLift_sandwich_slice]
  unfold physicalMixedEvolution
  change W*referenceSliceMatrix (averageIsometryOutput (reservoirInjection d (J := J) m ψ)) r s*Wᴴ=
    W*physicalPreparedBlock d (J := J) m (referenceSlice d (outer ψ ψ) r s)*Wᴴ
  congr 2
  ext x y
  exact reservoirInjection_average d m ψ (r,x) (s,y)

#print axioms pureReservoirOutput_average_slice

end
end FastScramblers
