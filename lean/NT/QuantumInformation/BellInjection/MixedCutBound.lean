import NT.QuantumInformation.BellInjection.ReferenceBellBlocks
import NT.QuantumInformation.BellInjection.SustainedDephasing

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {R : Type*} [Fintype R] [DecidableEq R]
variable {J : Type*} [Fintype J]

/-- The normalized mixed state of the reference and the hubs in a
fixed observed-bath block. Its slices are the exact hidden trace. -/
def averagedReferenceBlock (m : ℕ) (g t visible : ℝ) (ψ : R×Site d→ℂ) :
    Matrix (RefHubs R d) (RefHubs R d) ℂ :=
  fun x y => hiddenAveragedEvolution d J m g t visible
    (appendMixedHub d (referenceSlice d (outer ψ ψ) x.1 y.1)) x.2 y.2

lemma averagedReferenceBlock_sum (m : ℕ) (g t visible : ℝ) (ψ : R×Site d→ℂ) :
    averagedReferenceBlock d (J := J) m g t visible ψ =
      ∑ u : BellLabel d, ∑ v : BellLabel d,
        mixedBlockFactor d J m g t visible u v • refBellBlock d ψ u v := by
  ext x y
  unfold averagedReferenceBlock
  rw [mixed_bath_exact_blocks]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,refBellBlock,extendHub_sandwich_entry]
  rfl

lemma referenceBellPinch_blockSum (ψ : R×Site d→ℂ) :
    referenceBellPinch d (outer ψ ψ)=∑ u : BellLabel d,refBellBlock d ψ u u := by
  ext x y
  simp only [Matrix.sum_apply,refBellBlock,extendHub_sandwich_entry,referenceBellPinch,bellPinch]
  rfl

lemma averagedReference_error_sum (m : ℕ) [NeZero m] (g t visible : ℝ) (ψ : R×Site d→ℂ) :
    averagedReferenceBlock d (J := J) m g t visible ψ-referenceBellPinch d (outer ψ ψ) =
      ∑ u : BellLabel d, ∑ v : BellLabel d,
        if u=v then 0 else mixedBlockFactor d J m g t visible u v • refBellBlock d ψ u v := by
  rw [averagedReferenceBlock_sum,referenceBellPinch_blockSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have he : (∑ v : BellLabel d, if u=v then refBellBlock d ψ u u else 0)=refBellBlock d ψ u u := by simp
  conv_lhs => rw [← he,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : u=v
  · subst v
    simp [mixedBlockFactor_diagonal]
  · simp [h]

theorem averagedReference_trace_error (m : ℕ) [NeZero m] (g t visible η : ℝ) (hη : 0≤η)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1)
    (h : ∀ u v : BellLabel d, u≠v → ‖mixedBlockFactor d J m g t visible u v‖≤η) :
    TraceBound (averagedReferenceBlock d (J := J) m g t visible ψ-referenceBellPinch d (outer ψ ψ))
      ((d:ℝ)^4*η) := by
  rw [averagedReference_error_sum]
  let b : ℝ := (Fintype.card (BellLabel d):ℝ)
  have hterm (u v : BellLabel d) : TraceBound
      (if u=v then 0 else mixedBlockFactor d J m g t visible u v • refBellBlock d ψ u v) η := by
    by_cases he : u=v
    · rw [if_pos he]
      exact fun W _ => by simpa using hη
    · rw [if_neg he]
      exact ((refBellBlock_traceBound d ψ hψ u v).smul
        (mixedBlockFactor d J m g t visible u v)).mono (by simpa using h u v he)
  have hsum := TraceBound.sum Finset.univ (fun u : BellLabel d =>
    ∑ v : BellLabel d, if u=v then 0 else mixedBlockFactor d J m g t visible u v • refBellBlock d ψ u v)
    (fun _ => b*η) (fun u _ => by
      have hh := TraceBound.sum Finset.univ (fun v : BellLabel d =>
        if u=v then 0 else mixedBlockFactor d J m g t visible u v • refBellBlock d ψ u v)
        (fun _ => η) (fun v _ => hterm u v)
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b] using hh)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b,bellLabel_card,Nat.cast_mul] at hsum
  exact hsum.mono (by ring_nf; rfl)

variable {K L : Type*} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

/-- The mixed estimate passes to a retained subsystem after arranging
its coordinates and the discarded coordinates as a product. The
reference may be present on either side. -/
theorem retainedReference_trace_error (m n : ℕ) [NeZero m] {γ T t visible : ℝ}
    (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : K×L≃RefHubs R d) :
    TraceBound (traceOutRight ((averagedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ).submatrix e e)-
      traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix e e))
      ((d:ℝ)^4*dephasingEnvelope d γ T c) := by
  have h := averagedReference_trace_error d (J := J) m (collectiveScale γ n) t visible _
    (dephasingEnvelope_nonneg d γ T c) ψ hψ
    (fun u v huv => fractional_dephasing d m n hγ hT ht₀ ht₁ hn hsize hhidden visible u v huv)
  have hh := (h.reindex e).traceOutRight
  change TraceBound (traceOutRight
    (((averagedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ).submatrix e e)-
      ((referenceBellPinch d (outer ψ ψ)).submatrix e e))) _ at hh
  rw [traceOutRight_sub] at hh
  exact hh

theorem retainedReference_opNorm_error (m n : ℕ) [NeZero m] {γ T t visible : ℝ}
    (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : K×L≃RefHubs R d) :
    ‖traceOutRight ((averagedReferenceBlock d (J := J) m (collectiveScale γ n) t visible ψ).submatrix e e)-
      traceOutRight ((referenceBellPinch d (outer ψ ψ)).submatrix e e)‖≤
      (d:ℝ)^4*dephasingEnvelope d γ T c :=
  (retainedReference_trace_error d (J := J) m n hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ e).opNorm_le

#print axioms averagedReference_trace_error
#print axioms retainedReference_trace_error
#print axioms retainedReference_opNorm_error

end
end FastScramblers
