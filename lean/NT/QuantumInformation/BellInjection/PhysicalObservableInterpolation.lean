import NT.QuantumInformation.BellInjection.PhysicalVectorInterpolation
import NT.QuantumInformation.BellInjection.EntropyCutLipschitz

open Finset Matrix WithLp
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]

lemma euclideanSize_single_one {K : Type*} [Fintype K] [DecidableEq K] (i : K) :
    euclideanSize (Pi.single i (1:ℂ))=1 := by
  apply (sq_eq_sq₀ (euclideanSize_nonneg _) zero_le_one).mp
  rw [euclideanSize_sq]
  simp only [Pi.single_apply,apply_ite (fun z : ℂ => ‖z‖^2),norm_one,norm_zero,one_pow,
    zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma averageIsometryOutput_col_outer {Z : Type*} [Fintype Z] (W : Matrix Z I ℂ) :
    averageIsometryOutput W=(Fintype.card I:ℂ)⁻¹ • ∑ i : I,outer (W.col i) (W.col i) := by
  unfold averageIsometryOutput
  congr 1
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,outer,Matrix.col,Matrix.transpose_apply]

lemma TraceBound.sub_of_bounds {Z : Type*} [Fintype Z] [DecidableEq Z]
    {M N : Matrix Z Z ℂ} {u v : ℝ} (hM : TraceBound M u) (hN : TraceBound N v) :
    TraceBound (M-N) (u+v) := by
  intro W hW
  rw [Matrix.mul_sub,Matrix.trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hM W hW) (hN W hW))

/-- Compare the two mixed comparators by averaging the same pure
output comparison over an actual orthonormal reservoir basis. -/
theorem averageIsometryOutput_traceBound_sub
    (W V : Matrix (A×B) I ℂ) (hW : Wᴴ*W=1) (hV : Vᴴ*V=1) {δ : ℝ}
    (hWV : ∀ a : I→ℂ,euclideanSize a=1 → euclideanSize ((W *ᵥ a)-(V *ᵥ a))≤δ) :
    TraceBound (averageIsometryOutput W-averageIsometryOutput V) (2*δ) := by
  have hterm (i : I) : TraceBound
      (outer (W.col i) (W.col i)-outer (V.col i) (V.col i)) (2*δ) := by
    let a : I→ℂ := Pi.single i (1:ℂ)
    have ha : euclideanSize a=1 := euclideanSize_single_one i
    have h := hWV a ha
    have hW' := (euclideanSize_mulVec_of_gram W hW a).trans ha
    have hV' := (euclideanSize_mulVec_of_gram V hV a).trans ha
    change euclideanSize (W *ᵥ Pi.single i (1:ℂ)-V *ᵥ Pi.single i (1:ℂ))≤δ at h
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h
    change euclideanSize (W *ᵥ Pi.single i (1:ℂ))=1 at hW'
    change euclideanSize (V *ᵥ Pi.single i (1:ℂ))=1 at hV'
    rw [Matrix.mulVec_single_one] at hW' hV'
    refine (traceBound_outer_sub (W.col i) (V.col i)).mono ?_
    rw [hW',hV',show (1:ℝ)+1=2 by norm_num]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hsum := TraceBound.sum Finset.univ
    (fun i => outer (W.col i) (W.col i)-outer (V.col i) (V.col i))
    (fun _ => 2*δ) (fun i _ => hterm i)
  rw [averageIsometryOutput_col_outer,averageIsometryOutput_col_outer,← smul_sub,← Finset.sum_sub_distrib]
  refine (hsum.smul ((Fintype.card I:ℂ)⁻¹)).mono ?_
  simp only [norm_inv,Complex.norm_natCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

/-- The trace observable changes by at most four times the pure
output variation: two from the actual state and two from its mixed
comparator. -/
theorem haarCutDelta_output_interpolation
    (W V : Matrix (A×B) I ℂ) (hW : Wᴴ*W=1) (hV : Vᴴ*V=1) {δ : ℝ}
    (hWV : ∀ a : I→ℂ,euclideanSize a=1 → euclideanSize ((W *ᵥ a)-(V *ᵥ a))≤δ)
    (ξ : ComplexUnitSphere I) :
    |dualTraceNorm (haarCutDelta W ξ)-dualTraceNorm (haarCutDelta V ξ)| ≤ 4*δ := by
  let a := sphereCoordinates I ξ
  have ha : euclideanSize a=1 := sphereCoordinates_size I ξ
  have hWa : euclideanSize (W *ᵥ a)=1 := (euclideanSize_mulVec_of_gram W hW _).trans ha
  have hVa : euclideanSize (V *ᵥ a)=1 := (euclideanSize_mulVec_of_gram V hV _).trans ha
  have hP : TraceBound (haarOutputCut W ξ-haarOutputCut V ξ) (2*δ) := by
    unfold haarOutputCut
    rw [← traceOutRight_sub]
    apply TraceBound.traceOutRight
    refine (traceBound_outer_sub (W *ᵥ a) (V *ᵥ a)).mono ?_
    rw [hWa,hVa,show (1:ℝ)+1=2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hWV a ha) (by norm_num)
  have hM := (averageIsometryOutput_traceBound_sub W V hW hV hWV).traceOutRight
  rw [traceOutRight_sub] at hM
  refine (abs_dualTraceNorm_sub_le _ _).trans ((dualTraceNorm_le_iff _ _).mpr ?_)
  unfold haarCutDelta
  have h := hP.sub_of_bounds hM
  convert h using 1
  · abel
  · ring

/-- Entropy interpolation uses the purification Lipschitz theorem
directly; no continuity estimate with a rank restriction is needed. -/
theorem haarCutEntropy_output_interpolation
    (W V : Matrix (A×B) I ℂ) (hW : Wᴴ*W=1) (hV : Vᴴ*V=1) {δ : ℝ}
    (hWV : ∀ a : I→ℂ,euclideanSize a=1 → euclideanSize ((W *ᵥ a)-(V *ᵥ a))≤δ)
    (ξ : ComplexUnitSphere I) :
    |vonNeumannEntropy (haarOutputCut W ξ)-vonNeumannEntropy (haarOutputCut V ξ)| ≤
      (entropyCutLipschitzConstant A:ℝ)*δ := by
  let a := sphereCoordinates I ξ
  let x : EuclideanSpace ℂ (A×B) := WithLp.toLp 2 (W *ᵥ a)
  let y : EuclideanSpace ℂ (A×B) := WithLp.toLp 2 (V *ᵥ a)
  have ha : euclideanSize a=1 := sphereCoordinates_size I ξ
  have hx : ‖x‖≤1 := ((euclideanSize_mulVec_of_gram W hW _).trans ha).le
  have hy : ‖y‖≤1 := ((euclideanSize_mulVec_of_gram V hV _).trans ha).le
  have hxy : ‖x-y‖≤δ := hWV a ha
  have hL : 0≤(entropyCutLipschitzConstant A:ℝ) := (entropyCutLipschitzConstant A).coe_nonneg
  have h1 := (cutEntropy_unitBall_le y x hy hx).trans (mul_le_mul_of_nonneg_left hxy hL)
  have h2 := cutEntropy_unitBall_le x y hx hy
  rw [norm_sub_rev] at h2
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hxy hL)
  change vonNeumannEntropy (haarOutputCut V ξ)-vonNeumannEntropy (haarOutputCut W ξ)≤_ at h2'
  rw [abs_le]
  exact ⟨by linarith only [h2'],h1⟩

section physical
variable (d : ℕ) [NeZero d]
variable {R O J U V : Type*} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype O] [Fintype J]
variable [Fintype U] [DecidableEq U] [Nonempty U] [Fintype V] [DecidableEq V]
local instance (priority := high) {K L : Type*} : DecidableEq (K⊕L) :=
  fun a b => Classical.propDecidable (a=b)

theorem physicalHaar_trace_observable_input_time_bound (m : ℕ) [NeZero m]
    (g t s : ℝ) (ψ φ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) (hφ : euclideanSize φ=1)
    (e : U×V ≃ Hubs d) (ξ : ComplexUnitSphere (ReservoirBasis d (O⊕J) m)) :
    let W := physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e
    let Z := physicalCutReservoirOutput d (O := O) (J := J) m g s φ e
    |dualTraceNorm (haarCutDelta W ξ)-dualTraceNorm (haarCutDelta Z ξ)| ≤
      4*(euclideanSize (ψ-φ)+physicalPropagatorTimeConstant (O⊕J) g*|t-s|) :=
  haarCutDelta_output_interpolation _ _
    (physicalCutReservoirOutput_gram d (O := O) (J := J) m g t ψ hψ e)
    (physicalCutReservoirOutput_gram d (O := O) (J := J) m g s φ hφ e)
    (fun χ hχ => physicalCutReservoirOutput_input_time_bound d m g t s ψ φ hφ χ hχ e) ξ

theorem physicalHaar_entropy_observable_input_time_bound (m : ℕ) [NeZero m]
    (g t s : ℝ) (ψ φ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) (hφ : euclideanSize φ=1)
    (e : U×V ≃ Hubs d) (ξ : ComplexUnitSphere (ReservoirBasis d (O⊕J) m)) :
    let W := physicalEntropyCutReservoirOutput d (O := O) (J := J) m g t ψ e
    let Z := physicalEntropyCutReservoirOutput d (O := O) (J := J) m g s φ e
    |vonNeumannEntropy (haarOutputCut W ξ)-vonNeumannEntropy (haarOutputCut Z ξ)| ≤
      (entropyCutLipschitzConstant (PhysicalCutNoRefIndex U O m):ℝ)*
        (euclideanSize (ψ-φ)+physicalPropagatorTimeConstant (O⊕J) g*|t-s|) :=
  haarCutEntropy_output_interpolation _ _
    (physicalEntropyCutReservoirOutput_gram d (O := O) (J := J) m g t ψ hψ e)
    (physicalEntropyCutReservoirOutput_gram d (O := O) (J := J) m g s φ hφ e)
    (fun χ hχ => physicalEntropyCutReservoirOutput_input_time_bound d m g t s ψ φ hφ χ hχ e) ξ

end physical

#print axioms averageIsometryOutput_traceBound_sub
#print axioms physicalHaar_trace_observable_input_time_bound
#print axioms physicalHaar_entropy_observable_input_time_bound

end
end FastScramblers
