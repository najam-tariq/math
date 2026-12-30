import NT.QuantumInformation.BellInjection.HaarFirstMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {X A B : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Fintype B]

def haarOutputCut (W : Matrix (A×B) X ℂ) (ξ : ComplexUnitSphere X) : Matrix A A ℂ :=
  traceOutRight (outer (W *ᵥ sphereCoordinates X ξ) (W *ᵥ sphereCoordinates X ξ))

lemma continuous_haarOutputCut_entry (W : Matrix (A×B) X ℂ) (i j : A) :
    Continuous (fun ξ => haarOutputCut W ξ i j) := by
  have hvec (p : A×B) : Continuous (fun ξ : ComplexUnitSphere X =>
      (W *ᵥ sphereCoordinates X ξ) p) := by
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ (fun k _ => continuous_const.mul (continuous_sphereCoordinate X k))
  exact continuous_finset_sum _ (fun k _ => (hvec (i,k)).mul (hvec (j,k)).star)

lemma integrable_haar_continuous {f : ComplexUnitSphere X → ℂ} (h : Continuous f) :
    Integrable f (complexHaarInput X) := by
  letI : CompactSpace (ComplexUnitSphere X) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {U : Type*} [Fintype U]

lemma trace_mul_sum_prod (M N : Matrix U U ℂ) :
    Matrix.trace (M*N) = ∑ ij : U×U, M ij.1 ij.2 * N ij.2 ij.1 := by
  rw [Fintype.sum_prod_type]
  rfl

lemma trace_mul_sub_sq (M N : Matrix U U ℂ) :
    squareTrace (M-N) = squareTrace M - (2:ℂ)*Matrix.trace (M*N) + squareTrace N := by
  unfold squareTrace
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_sub,Matrix.trace_mul_comm N M]
  ring

lemma integral_haar_cut_trace_mul (W : Matrix (A×B) X ℂ) (N : Matrix A A ℂ) :
    (∫ ξ,Matrix.trace (haarOutputCut W ξ*N) ∂complexHaarInput X) =
      Matrix.trace (traceOutRight (averageIsometryOutput W)*N) := by
  simp_rw [trace_mul_sum_prod]
  have h (p : A×A) := integrable_haar_continuous (continuous_haarOutputCut_entry W p.1 p.2)
  rw [integral_finset_sum _ (fun p _ => (h p).mul_const (N p.2 p.1))]
  apply Finset.sum_congr rfl
  intro p _
  have he := congrArg (fun M : Matrix A A ℂ => M p.1 p.2) (complexHaar_mean_cut_output W)
  change (∫ ξ,haarOutputCut W ξ p.1 p.2 ∂complexHaarInput X) =
    traceOutRight (averageIsometryOutput W) p.1 p.2 at he
  exact (integral_mul_const _ (fun ξ => haarOutputCut W ξ p.1 p.2)).trans
    (congrArg (fun z : ℂ => z * N p.2 p.1) he)

lemma continuous_haar_sqtrace (W : Matrix (A×B) X ℂ) :
    Continuous (fun ξ => squareTrace (haarOutputCut W ξ)) := by
  simp_rw [squareTrace_eq]
  exact continuous_finset_sum _ (fun p _ =>
    (continuous_haarOutputCut_entry W p.1 p.2).mul (continuous_haarOutputCut_entry W p.2 p.1))

lemma continuous_haar_trace_mul (W : Matrix (A×B) X ℂ) (N : Matrix A A ℂ) :
    Continuous (fun ξ => Matrix.trace (haarOutputCut W ξ*N)) := by
  simp_rw [trace_mul_sum_prod]
  exact continuous_finset_sum _ (fun p _ =>
    (continuous_haarOutputCut_entry W p.1 p.2).mul continuous_const)

theorem complexHaar_expected_centered_cut_trace_square (W : Matrix (A×B) X ℂ) :
    (∫ ξ,squareTrace (haarOutputCut W ξ-traceOutRight (averageIsometryOutput W)) ∂complexHaarInput X) =
      ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ))*
        (squareTrace (traceOutRight (averageIsometryOutput W))+
          squareTrace (traceOutLeft (averageIsometryOutput W))) -
        squareTrace (traceOutRight (averageIsometryOutput W)) := by
  let N := traceOutRight (averageIsometryOutput W)
  let μ := complexHaarInput X
  let f := fun ξ => squareTrace (haarOutputCut W ξ)
  let g := fun ξ => Matrix.trace (haarOutputCut W ξ * N)
  let c := fun _ : ComplexUnitSphere X => squareTrace N
  have h₁ : Integrable f μ := integrable_haar_continuous (continuous_haar_sqtrace W)
  have h₂ : Integrable g μ := integrable_haar_continuous (continuous_haar_trace_mul W N)
  have h₂' : Integrable (fun ξ => (2:ℂ)*g ξ) μ := h₂.const_mul 2
  have hc : Integrable c μ := integrable_const _
  calc
    _ = ∫ ξ,(f ξ-(2:ℂ)*g ξ)+c ξ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => trace_mul_sub_sq (haarOutputCut W ξ) N
    _ = (∫ ξ,f ξ-(2:ℂ)*g ξ ∂μ) + ∫ ξ,c ξ ∂μ :=
      integral_add (h₁.sub h₂') hc
    _ = (∫ ξ,f ξ ∂μ) - (∫ ξ,(2:ℂ)*g ξ ∂μ) + ∫ ξ,c ξ ∂μ :=
      congrArg (fun z : ℂ => z + ∫ ξ,c ξ ∂μ) (integral_sub h₁ h₂')
    _ = _ := by
      have hp := complexHaar_expected_cut_purity W
      change (∫ ξ,f ξ ∂μ)=_ at hp
      have hg := integral_haar_cut_trace_mul W N
      change (∫ ξ,g ξ ∂μ)=squareTrace N at hg
      have hconst : (∫ ξ,c ξ ∂μ) = squareTrace N := by simp [c,μ]
      have hmul : (∫ ξ,(2:ℂ)*g ξ ∂μ) = 2 * (∫ ξ,g ξ ∂μ) :=
        integral_const_mul (2:ℂ) g
      rw [hmul,hp,hg,hconst]
      ring

lemma traceOutRight_hermitian {M : Matrix (A×B) (A×B) ℂ} (h : M.IsHermitian) :
    (traceOutRight M).IsHermitian := by
  ext i j
  change star (∑ k : B,M (j,k) (i,k))=∑ k : B,M (i,k) (j,k)
  simp_rw [star_sum,h.apply]

lemma traceOutLeft_hermitian {M : Matrix (A×B) (A×B) ℂ} (h : M.IsHermitian) :
    (traceOutLeft M).IsHermitian := by
  ext i j
  change star (∑ k : A,M (k,j) (k,i))=∑ k : A,M (k,i) (k,j)
  simp_rw [star_sum,h.apply]

lemma outer_self_hermitian {Y : Type*} (v : Y → ℂ) : (outer v v).IsHermitian := by
  ext i j
  change star (v j*star (v i))=v i*star (v j)
  rw [StarMul.star_mul,star_star]

lemma averageIsometryOutput_hermitian (W : Matrix (A×B) X ℂ) :
    (averageIsometryOutput W).IsHermitian := by
  ext p q
  let c := (Fintype.card X:ℂ)⁻¹
  have hc : star c = c := by simp [c]
  change star (c*(W*Wᴴ) q p)=c*(W*Wᴴ) p q
  rw [StarMul.star_mul,hc,(Matrix.isHermitian_mul_conjTranspose_self W).apply,mul_comm]

/-- The squared Hilbert–Schmidt norm is the sum of squared absolute
values of every matrix entry. -/
def hilbertSchmidtSq (M : Matrix U U ℂ) : ℝ :=
  ∑ ij : U×U,Complex.normSq (M ij.1 ij.2)

lemma hilbertSchmidtSq_nonneg (M : Matrix U U ℂ) : 0 ≤ hilbertSchmidtSq M :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma squareTrace_eq_ofReal_hilbertSchmidtSq {M : Matrix U U ℂ} (h : M.IsHermitian) :
    squareTrace M = (hilbertSchmidtSq M:ℂ) := by
  rw [squareTrace_eq,hilbertSchmidtSq,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← h.apply p.2 p.1]
  exact Complex.mul_conj _

/-- Eq. (2), second statement: the actual expected squared Hilbert–Schmidt
deviation of a pure cut from its mixed comparator is bounded by the
purity of the complementary mixed cut. -/
theorem complexHaar_cut_variance_le_complement_purity (W : Matrix (A×B) X ℂ) :
    (∫ ξ,hilbertSchmidtSq (haarOutputCut W ξ-traceOutRight (averageIsometryOutput W))
      ∂complexHaarInput X) ≤ (squareTrace (traceOutLeft (averageIsometryOutput W))).re := by
  let N := traceOutRight (averageIsometryOutput W)
  let M := traceOutLeft (averageIsometryOutput W)
  have hW := averageIsometryOutput_hermitian W
  have hN := traceOutRight_hermitian hW
  have hM := traceOutLeft_hermitian hW
  have hξ (ξ : ComplexUnitSphere X) : (haarOutputCut W ξ-N).IsHermitian :=
    (traceOutRight_hermitian (outer_self_hermitian (W *ᵥ sphereCoordinates X ξ))).sub hN
  have h := complexHaar_expected_centered_cut_trace_square W
  change (∫ ξ,squareTrace (haarOutputCut W ξ-N) ∂complexHaarInput X) =
    ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ))*(squareTrace N+squareTrace M)-squareTrace N at h
  let z := fun ξ => hilbertSchmidtSq (haarOutputCut W ξ-N)
  have he : (∫ ξ,squareTrace (haarOutputCut W ξ-N) ∂complexHaarInput X) =
      Complex.ofReal (∫ ξ,z ξ ∂complexHaarInput X) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      squareTrace_eq_ofReal_hilbertSchmidtSq (hξ ξ))).trans integral_complex_ofReal
  rw [he,squareTrace_eq_ofReal_hilbertSchmidtSq hN,squareTrace_eq_ofReal_hilbertSchmidtSq hM] at h
  rw [squareTrace_eq_ofReal_hilbertSchmidtSq hM,Complex.ofReal_re]
  have hr := congrArg Complex.re h
  have hr' : (∫ ξ,hilbertSchmidtSq (haarOutputCut W ξ-N) ∂complexHaarInput X) =
      ((Fintype.card X:ℝ)/(Fintype.card X+1:ℕ))*(hilbertSchmidtSq N+hilbertSchmidtSq M) -
        hilbertSchmidtSq N := by
    simpa only [← Complex.ofReal_natCast,← Complex.ofReal_div,
      ← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re] using hr
  change (∫ ξ,hilbertSchmidtSq (haarOutputCut W ξ-N) ∂complexHaarInput X) ≤ hilbertSchmidtSq M
  rw [hr']
  have hd : (0:ℝ)<(Fintype.card X+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hc : (Fintype.card X:ℝ)/(Fintype.card X+1:ℕ) ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    have hc : (Fintype.card X:ℝ) ≤ ((Fintype.card X+1:ℕ):ℝ) := by
      exact_mod_cast Nat.le_succ (Fintype.card X)
    simpa only [one_mul] using hc
  have hm : 0 ≤ hilbertSchmidtSq N + hilbertSchmidtSq M :=
    add_nonneg (hilbertSchmidtSq_nonneg N) (hilbertSchmidtSq_nonneg M)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hm]

#print axioms complexHaar_expected_centered_cut_trace_square
#print axioms complexHaar_cut_variance_le_complement_purity

end
end FastScramblers
