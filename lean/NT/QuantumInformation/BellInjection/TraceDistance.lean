import NT.QuantumInformation.BellInjection.HaarCutVariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Topology
namespace FastScramblers
noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma hilbertSchmidtSq_columns (M : Matrix U U ℂ) :
    hilbertSchmidtSq M = ∑ j : U,euclideanSize (fun i => M i j)^2 := by
  unfold hilbertSchmidtSq
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [Complex.normSq_eq_norm_sq,euclideanSize_sq]

lemma hilbertSchmidtSq_le_card (W : Matrix U U ℂ) (hW : ‖W‖ ≤ 1) :
    hilbertSchmidtSq W ≤ Fintype.card U := by
  rw [hilbertSchmidtSq_columns,← show (∑ _j : U,(1:ℝ)) = (Fintype.card U:ℝ) by simp]
  apply Finset.sum_le_sum
  intro j _
  have hb : euclideanSize (Pi.single j (1:ℂ)) = 1 := by
    have hb' : euclideanSize (Pi.single j (1:ℂ))^2=1^2 := by
      rw [euclideanSize_sq]
      simp only [Pi.single_apply,apply_ite (fun z : ℂ => ‖z‖^2),norm_one,one_pow,norm_zero,
        zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact (sq_eq_sq₀ (euclideanSize_nonneg _) zero_le_one).mp hb'
  have hc := euclideanSize_mulVec W (Pi.single j (1:ℂ))
  rw [Matrix.mulVec_single_one,hb,mul_one] at hc
  simpa only [one_pow] using (sq_le_sq₀ (euclideanSize_nonneg _) zero_le_one).mpr (hc.trans hW)

/-- The trace norm is bounded by the Hilbert–Schmidt norm times the
square root of the dimension, in its operator-dual formulation. -/
theorem traceBound_of_hilbertSchmidtSq (M : Matrix U U ℂ) :
    TraceBound M (Real.sqrt ((Fintype.card U:ℝ)*hilbertSchmidtSq M)) := by
  intro W hW
  rw [trace_mul_sum_prod]
  let f : U×U → ℝ := fun p => ‖W p.1 p.2‖
  let g : U×U → ℝ := fun p => ‖M p.2 p.1‖
  have hnorm : ‖∑ p : U×U,W p.1 p.2*M p.2 p.1‖ ≤ ∑ p : U×U,f p*g p := by
    simpa only [norm_mul] using (norm_sum_le Finset.univ (fun p : U×U => W p.1 p.2*M p.2 p.1))
  have hf : (∑ p : U×U,f p^2) = hilbertSchmidtSq W := by
    simp only [f,hilbertSchmidtSq,Complex.sq_norm]
  have hg : (∑ p : U×U,g p^2) = hilbertSchmidtSq M := by
    simp only [g,hilbertSchmidtSq,Complex.sq_norm,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hf,hg] at hcs
  apply hnorm.trans
  have hp : 0 ≤ (Fintype.card U:ℝ)*hilbertSchmidtSq M :=
    mul_nonneg (Nat.cast_nonneg _) (hilbertSchmidtSq_nonneg _)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun p _ =>
    mul_nonneg (norm_nonneg (W p.1 p.2)) (norm_nonneg (M p.2 p.1))))
    (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hp]
  exact hcs.trans (mul_le_mul_of_nonneg_right (hilbertSchmidtSq_le_card W hW) (hilbertSchmidtSq_nonneg _))

def traceTestValues (M : Matrix U U ℂ) : Set ℝ :=
  {r | ∃ W : Matrix U U ℂ, ‖W‖ ≤ 1 ∧ ‖Matrix.trace (W*M)‖ = r}

/-- Trace norm as the supremum over all operator-norm contractions. -/
def dualTraceNorm (M : Matrix U U ℂ) : ℝ := sSup (traceTestValues M)

lemma zero_mem_traceTestValues (M : Matrix U U ℂ) : 0 ∈ traceTestValues M :=
  ⟨0,by simp,by simp⟩

lemma traceTestValues_bddAbove (M : Matrix U U ℂ) : BddAbove (traceTestValues M) := by
  refine ⟨Real.sqrt ((Fintype.card U:ℝ)*hilbertSchmidtSq M), ?_⟩
  rintro r ⟨W,hW,rfl⟩
  exact traceBound_of_hilbertSchmidtSq M W hW

theorem dualTraceNorm_le_iff (M : Matrix U U ℂ) (b : ℝ) :
    dualTraceNorm M ≤ b ↔ TraceBound M b := by
  constructor
  · intro hb W hW
    exact (le_csSup (traceTestValues_bddAbove M) ⟨W,hW,rfl⟩).trans hb
  · intro h
    apply csSup_le ⟨0,zero_mem_traceTestValues M⟩
    rintro r ⟨W,hW,rfl⟩
    exact h W hW

lemma dualTraceNorm_nonneg (M : Matrix U U ℂ) : 0 ≤ dualTraceNorm M :=
  le_csSup (traceTestValues_bddAbove M) (zero_mem_traceTestValues M)

lemma dualTraceNorm_hilbertSchmidt (M : Matrix U U ℂ) :
    dualTraceNorm M ≤ Real.sqrt ((Fintype.card U:ℝ)*hilbertSchmidtSq M) :=
  (dualTraceNorm_le_iff _ _).mpr (traceBound_of_hilbertSchmidtSq M)

lemma dualTraceNorm_add_le (M N : Matrix U U ℂ) :
    dualTraceNorm (M+N) ≤ dualTraceNorm M+dualTraceNorm N := by
  apply (dualTraceNorm_le_iff _ _).mpr
  intro W hW
  rw [Matrix.mul_add,Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add ((dualTraceNorm_le_iff _ _).mp le_rfl W hW)
    ((dualTraceNorm_le_iff _ _).mp le_rfl W hW))

lemma dualTraceNorm_neg (M : Matrix U U ℂ) : dualTraceNorm (-M) = dualTraceNorm M := by
  unfold dualTraceNorm
  apply congrArg sSup
  apply Set.ext
  intro r
  simp only [traceTestValues,Set.mem_setOf_eq,Matrix.mul_neg,Matrix.trace_neg,norm_neg]

lemma abs_dualTraceNorm_sub_le (M N : Matrix U U ℂ) :
    |dualTraceNorm M-dualTraceNorm N| ≤ dualTraceNorm (M-N) := by
  have h₁ := dualTraceNorm_add_le (M-N) N
  have h₂ := dualTraceNorm_add_le (N-M) M
  rw [sub_add_cancel] at h₁ h₂
  rw [← neg_sub M N,dualTraceNorm_neg] at h₂
  rw [abs_le]
  constructor <;> linarith

lemma continuous_hilbertSchmidtSq_entries {T : Type*} [TopologicalSpace T]
    (M : T → Matrix U U ℂ) (hM : ∀ i j,Continuous fun t => M t i j) :
    Continuous (fun t => hilbertSchmidtSq (M t)) :=
  continuous_finset_sum _ (fun p _ => Complex.continuous_normSq.comp (hM p.1 p.2))

lemma continuous_dualTraceNorm_entries {T : Type*} [TopologicalSpace T]
    (M : T → Matrix U U ℂ) (hM : ∀ i j,Continuous fun t => M t i j) :
    Continuous (fun t => dualTraceNorm (M t)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  let b := fun y => Real.sqrt ((Fintype.card U:ℝ)*hilbertSchmidtSq (M y-M x))
  have hcont : Continuous b := Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_hilbertSchmidtSq_entries (fun y => M y-M x) (fun i j => (hM i j).sub continuous_const)))
  have hzero : b x=0 := by simp [b,hilbertSchmidtSq]
  have hb : Filter.Tendsto b (𝓝 x) (𝓝 0) := hzero ▸ hcont.continuousAt
  exact squeeze_zero (fun y => dist_nonneg) (fun y => by
    rw [Real.dist_eq]
    exact (abs_dualTraceNorm_sub_le (M y) (M x)).trans (dualTraceNorm_hilbertSchmidt _)) hb

#print axioms traceBound_of_hilbertSchmidtSq
#print axioms dualTraceNorm_le_iff
#print axioms continuous_dualTraceNorm_entries

end
end FastScramblers
