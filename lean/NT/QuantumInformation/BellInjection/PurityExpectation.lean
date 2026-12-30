import NT.QuantumInformation.BellInjection.ReservoirAverage
import NT.QuantumInformation.BellInjection.SphereMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Kronecker
namespace FastScramblers
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {X Y : Type*} [Fintype X] [Fintype Y]

def matrixMean (μ : Measure Ω) (M : Ω→Matrix X X ℂ) : Matrix X X ℂ :=
  fun i j => ∫ w,M w i j ∂μ

lemma sandwich_entry_sum (W : Matrix Y X ℂ) (V : Matrix X Y ℂ) (M : Matrix X X ℂ)
    (i j : Y) :
    (W*M*V : Matrix Y Y ℂ) i j = ∑ a : X,∑ b : X,W i a*M a b*V b j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.mul_sum,mul_assoc]

lemma matrixMean_sandwich (μ : Measure Ω) (W : Matrix Y X ℂ) (V : Matrix X Y ℂ)
    (M : Ω→Matrix X X ℂ) (hM : ∀ i j,Integrable (fun w => M w i j) μ) :
    matrixMean μ (fun w => W*M w*V)=W*matrixMean μ M*V := by
  ext i j
  simp only [matrixMean,sandwich_entry_sum]
  have hi (a b : X) : Integrable (fun w => W i a*M w a b*V b j) μ :=
    ((hM a b).const_mul (W i a)).mul_const (V b j)
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hi a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => hi a b)]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (∫ w,W i a*M w a b ∂μ)*V b j :=
      integral_mul_const (V b j) (fun w => W i a*M w a b)
    _ = _ := congrArg (fun z : ℂ => z*V b j) (integral_const_mul (W i a) (fun w => M w a b))

lemma sandwich_entry_integrable (μ : Measure Ω) (W : Matrix Y X ℂ) (V : Matrix X Y ℂ)
    (M : Ω→Matrix X X ℂ) (hM : ∀ i j,Integrable (fun w => M w i j) μ) (i j : Y) :
    Integrable (fun w => (W*M w*V : Matrix Y Y ℂ) i j) μ := by
  simp only [sandwich_entry_sum]
  exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ =>
    ((hM a b).const_mul (W i a)).mul_const (V b j)))

variable {A B : Type*} [Fintype A] [Fintype B]

lemma integral_leftSwapTrace (μ : Measure Ω) (M : Ω→Matrix (TwoCopies A B) (TwoCopies A B) ℂ)
    (hM : ∀ i j,Integrable (fun w => M w i j) μ) :
    (∫ w,leftSwapTrace (M w) ∂μ)=leftSwapTrace (matrixMean μ M) := by
  unfold leftSwapTrace matrixMean
  exact integral_finset_sum _ (fun _ _ => hM _ _)

def tensorSquare (M : Matrix X X ℂ) : Matrix (X×X) (X×X) ℂ := M ⊗ₖ M

lemma densityTwoCopies_sandwich (W : Matrix (A×B) X ℂ) (M : Matrix X X ℂ) :
    densityTwoCopies (W*M*Wᴴ)=liftTwoCopy W (tensorSquare M) := by
  change ((W*M*Wᴴ) ⊗ₖ (W*M*Wᴴ)) = (W ⊗ₖ W)*(M ⊗ₖ M)*(W ⊗ₖ W)ᴴ
  rw [Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]

lemma outer_output (W : Matrix Y X ℂ) (a : X→ℂ) :
    outer (W *ᵥ a) (W *ᵥ a)=W*outer a a*Wᴴ := by
  ext i j
  rw [sandwich_entry_sum]
  simp only [outer,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,star_sum,StarMul.star_mul,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- If the reservoir's scalar two-copy integrals have the Haar value,
the expected reduced purity of the physical pure output is exactly
the sum of the two complementary mixed-state purities, with the
factor D/(D+1). Integrability and the moment are explicit hypotheses. -/
theorem expected_cut_purity_from_input_moment [Nonempty X] [DecidableEq X]
    (μ : Measure Ω) (ψ : Ω→X→ℂ) (W : Matrix (A×B) X ℂ)
    (hint : ∀ i j, Integrable (fun w => tensorSquare (outer (ψ w) (ψ w)) i j) μ)
    (hm : matrixMean μ (fun w => tensorSquare (outer (ψ w) (ψ w)))=inputTwoCopyMoment X) :
    (∫ w,squareTrace (traceOutRight (outer (W *ᵥ ψ w) (W *ᵥ ψ w))) ∂μ) =
      ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ))*
        (squareTrace (traceOutRight (averageIsometryOutput W))+
          squareTrace (traceOutLeft (averageIsometryOutput W))) := by
  simp_rw [← leftSwapTrace_twoCopies,outer_output,densityTwoCopies_sandwich]
  unfold liftTwoCopy
  rw [integral_leftSwapTrace _ _ (sandwich_entry_integrable μ _ _ _ hint),
    matrixMean_sandwich _ _ _ _ hint,hm]
  rw [leftSwapTrace_twoCopies]
  exact isometry_purity_from_input_moment W

#print axioms expected_cut_purity_from_input_moment

end
end FastScramblers
