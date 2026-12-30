import NT.QuantumInformation.BellInjection.HaarTraceDistance

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Sandwiching by a rectangular operator-norm contraction does not
increase the dual trace norm. The proof compresses each test to the
original space, where it is still a contraction. -/
theorem dualTraceNorm_rect_sandwich_le (L : Matrix J I ℂ) (hL : ‖L‖≤1) (M : Matrix I I ℂ) :
    dualTraceNorm (L*M*Lᴴ)≤dualTraceNorm M := by
  have hLa : ‖Lᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hM := (dualTraceNorm_le_iff M _).mp le_rfl
  apply (dualTraceNorm_le_iff _ _).mpr
  intro W hW
  have hc : ‖Lᴴ*W*L‖≤1 := by
    calc
      _ ≤ ‖Lᴴ*W‖*‖L‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Lᴴ‖*‖W‖)*‖L‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1*1)*1 := mul_le_mul
        (mul_le_mul hLa hW (norm_nonneg _) zero_le_one) hL (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have htrace : Matrix.trace (W*(L*M*Lᴴ))=Matrix.trace ((Lᴴ*W*L)*M) := by
    rw [← Matrix.mul_assoc W (L*M) Lᴴ, Matrix.trace_mul_comm (W*(L*M)) Lᴴ]
    simp only [Matrix.mul_assoc]
  rw [htrace]
  exact hM _ hc

/-- A rectangular isometry leaves the trace norm exactly unchanged.
This permits padding and compressing an input's reference support
without changing the trace-distance conclusion. -/
theorem dualTraceNorm_isometric_sandwich (L : Matrix J I ℂ) (hL : Lᴴ*L=1) (M : Matrix I I ℂ) :
    dualTraceNorm (L*M*Lᴴ)=dualTraceNorm M := by
  have h1 : ‖(1 : Matrix I I ℂ)‖≤1 := by
    apply opNorm_le_of_size_mulVec _ zero_le_one
    intro a
    rw [Matrix.one_mulVec,one_mul]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self L
  rw [hL] at hn
  have he : ‖L‖≤1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two,← hn,one_pow]
    exact h1
  have hLa : ‖Lᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have h₁ := dualTraceNorm_rect_sandwich_le L he M
  have h₂ := dualTraceNorm_rect_sandwich_le Lᴴ hLa (L*M*Lᴴ)
  have hBack : Lᴴ*(L*M*Lᴴ)*(Lᴴ)ᴴ=M := by
    rw [Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc Lᴴ (L*M) Lᴴ,
      ← Matrix.mul_assoc Lᴴ L M,hL,Matrix.one_mul,Matrix.mul_assoc,hL,Matrix.mul_one]
  rw [hBack] at h₂
  exact le_antisymm h₁ h₂

#print axioms dualTraceNorm_isometric_sandwich

end
end FastScramblers
