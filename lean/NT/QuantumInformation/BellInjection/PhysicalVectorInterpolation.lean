import NT.QuantumInformation.BellInjection.PhysicalTimeInterpolation
import NT.QuantumInformation.BellInjection.PhysicalHaarEntropy

open Finset Matrix WithLp
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

lemma euclideanSize_add_le {I : Type*} [Fintype I] [DecidableEq I] (a b : I→ℂ) :
    euclideanSize (a+b)≤euclideanSize a+euclideanSize b := by
  unfold euclideanSize
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma euclideanSize_comp_equiv {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] (e : I ≃ K) (a : K→ℂ) :
    euclideanSize (a ∘ e)=euclideanSize a := by
  apply (sq_eq_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
  simp only [euclideanSize_sq,Function.comp_apply]
  exact e.sum_comp (fun k => ‖a k‖^2)

lemma euclideanSize_tensor_vectors {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] (a : I→ℂ) (b : K→ℂ) :
    euclideanSize (fun p : I×K => a p.1*b p.2)=euclideanSize a*euclideanSize b := by
  apply (sq_eq_sq₀ (euclideanSize_nonneg _) (mul_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _))).mp
  simp only [euclideanSize_sq,mul_pow,norm_mul,Fintype.sum_prod_type,Finset.sum_mul_sum]

lemma submatrix_rows_mulVec {I K Z : Type*} [Fintype Z]
    (W : Matrix K Z ℂ) (e : I→K) (χ : Z→ℂ) :
    W.submatrix e id *ᵥ χ = (W *ᵥ χ) ∘ e := rfl

variable (d : ℕ) [NeZero d]
variable {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J]

lemma reservoirInjection_value (m : ℕ) (ψ : R×Site d→ℂ)
    (χ : ReservoirBasis d J m→ℂ) :
    reservoirInjection d (J := J) m ψ *ᵥ χ =
      (fun p : (R×Site d)×ReservoirBasis d J m => ψ p.1*χ p.2) ∘ injectionLayout d R J m := by
  ext p
  let q := injectionLayout d R J m p
  change (∑ y : ReservoirBasis d J m,(if q.2=y then ψ q.1 else 0)*χ y)=ψ q.1*χ q.2
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma reservoirInjection_size (m : ℕ) (ψ : R×Site d→ℂ) (χ : ReservoirBasis d J m→ℂ) :
    euclideanSize (reservoirInjection d (J := J) m ψ *ᵥ χ)=euclideanSize ψ*euclideanSize χ := by
  rw [reservoirInjection_value,euclideanSize_comp_equiv,euclideanSize_tensor_vectors]

lemma reservoirInjection_mulVec_sub_input (m : ℕ) (ψ φ : R×Site d→ℂ)
    (χ : ReservoirBasis d J m→ℂ) :
    (reservoirInjection d (J := J) m ψ *ᵥ χ)-(reservoirInjection d (J := J) m φ *ᵥ χ) =
      reservoirInjection d (J := J) m (ψ-φ) *ᵥ χ := by
  rw [reservoirInjection_value,reservoirInjection_value,reservoirInjection_value]
  ext p
  simp only [Pi.sub_apply,Function.comp_apply,sub_mul]

/-- The full evolved output is jointly Lipschitz in the input vector
and time at each normalized reservoir. The coefficient is the
actual |g| times the number of physical spectator sites. -/
theorem pureReservoirOutput_input_time_bound (m : ℕ) (g t s : ℝ)
    (ψ φ : R×Site d→ℂ) (hφ : euclideanSize φ=1)
    (χ : ReservoirBasis d J m→ℂ) (hχ : euclideanSize χ=1) :
    euclideanSize ((pureReservoirOutput d (J := J) m g t ψ *ᵥ χ)-
      (pureReservoirOutput d (J := J) m g s φ *ᵥ χ)) ≤
        euclideanSize (ψ-φ)+physicalPropagatorTimeConstant J g*|t-s| := by
  let U := referencedPropagator d (J := J) (R := R) m g t
  let V := referencedPropagator d (J := J) (R := R) m g s
  let a := reservoirInjection d (J := J) m ψ *ᵥ χ
  let b := reservoirInjection d (J := J) m φ *ᵥ χ
  have ha : euclideanSize (a-b)=euclideanSize (ψ-φ) := by
    change euclideanSize ((reservoirInjection d m ψ *ᵥ χ)-(reservoirInjection d m φ *ᵥ χ))=_
    rw [reservoirInjection_mulVec_sub_input,reservoirInjection_size,hχ,mul_one]
  have hb : euclideanSize b=1 := by
    change euclideanSize (reservoirInjection d m φ *ᵥ χ)=1
    rw [reservoirInjection_size,hφ,hχ,mul_one]
  have hm : (U *ᵥ a)-(V *ᵥ b)=U *ᵥ (a-b)+(U-V) *ᵥ b := by
    rw [Matrix.mulVec_sub,Matrix.sub_mulVec]
    abel
  have hnorm : ‖U-V‖≤physicalPropagatorTimeConstant J g*|t-s| :=
    referencedPropagator_time_opNorm_bound d (J := J) (R := R) m g t s
  unfold pureReservoirOutput
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change euclideanSize ((U *ᵥ a)-(V *ᵥ b))≤_
  rw [hm]
  refine (euclideanSize_add_le _ _).trans ?_
  have hU : Uᴴ*U=1 := referencedPropagator_gram d (J := J) (R := R) m g t
  rw [euclideanSize_mulVec_of_gram _ hU,ha]
  apply add_le_add_right
  exact ((euclideanSize_mulVec (U-V) b).trans_eq (by rw [hb,mul_one])).trans hnorm

variable {O U V : Type*} [Fintype O] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

-- Match the finite enumeration used earlier by the cut-isometry theorems.
local instance (priority := high) {K L : Type*} : DecidableEq (K⊕L) :=
  fun a b => Classical.propDecidable (a=b)

theorem physicalCutReservoirOutput_input_time_bound (m : ℕ) [NeZero m]
    (g t s : ℝ) (ψ φ : R×Site d→ℂ) (hφ : euclideanSize φ=1)
    (χ : ReservoirBasis d (O⊕J) m→ℂ) (hχ : euclideanSize χ=1) (e : U×V ≃ Hubs d) :
    euclideanSize ((physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e *ᵥ χ)-
      (physicalCutReservoirOutput d (O := O) (J := J) m g s φ e *ᵥ χ)) ≤
        euclideanSize (ψ-φ)+physicalPropagatorTimeConstant (O⊕J) g*|t-s| := by
  unfold physicalCutReservoirOutput
  rw [submatrix_rows_mulVec,submatrix_rows_mulVec]
  let W := pureReservoirOutput d (J := O⊕J) m g t ψ *ᵥ χ
  let Z := pureReservoirOutput d (J := O⊕J) m g s φ *ᵥ χ
  change euclideanSize ((W-Z) ∘ (physicalCutEquiv d (R := R) (O := O) (J := J) m e))≤_
  rw [euclideanSize_comp_equiv]
  exact pureReservoirOutput_input_time_bound d m g t s ψ φ hφ χ hχ

theorem physicalEntropyCutReservoirOutput_input_time_bound (m : ℕ) [NeZero m]
    (g t s : ℝ) (ψ φ : R×Site d→ℂ) (hφ : euclideanSize φ=1)
    (χ : ReservoirBasis d (O⊕J) m→ℂ) (hχ : euclideanSize χ=1) (e : U×V ≃ Hubs d) :
    euclideanSize ((physicalEntropyCutReservoirOutput d (O := O) (J := J) m g t ψ e *ᵥ χ)-
      (physicalEntropyCutReservoirOutput d (O := O) (J := J) m g s φ e *ᵥ χ)) ≤
        euclideanSize (ψ-φ)+physicalPropagatorTimeConstant (O⊕J) g*|t-s| := by
  unfold physicalEntropyCutReservoirOutput
  rw [submatrix_rows_mulVec,submatrix_rows_mulVec]
  let W := physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e *ᵥ χ
  let Z := physicalCutReservoirOutput d (O := O) (J := J) m g s φ e *ᵥ χ
  change euclideanSize ((W-Z) ∘ moveCutReference (R := R) (U := U) (V := V) (K := O) (L := J) m)≤_
  rw [euclideanSize_comp_equiv]
  exact physicalCutReservoirOutput_input_time_bound d m g t s ψ φ hφ χ hχ e

#print axioms pureReservoirOutput_input_time_bound
#print axioms physicalCutReservoirOutput_input_time_bound
#print axioms physicalEntropyCutReservoirOutput_input_time_bound

end
end FastScramblers
