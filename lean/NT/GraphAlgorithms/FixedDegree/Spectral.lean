import NT.GraphAlgorithms.FixedDegree.BaseGap
import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped Matrix

namespace FixedDegree

/-- An upper bound on actual eigenvalues gives the same upper bound on
the quadratic form. Apply the spectral theorem to cI - A. -/
theorem real_spectral_upper {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (c : ℝ)
    (h : ∀ (t : ℝ) (v : V → ℝ), v ≠ 0 → A *ᵥ v = t • v → t ≤ c)
    (f : V → ℝ) : f ⬝ᵥ (A *ᵥ f) ≤ c * sqNorm f := by
  let M : Matrix V V ℝ := c • 1 - A
  have hM : M.IsHermitian := by
    unfold Matrix.IsHermitian at hA ⊢
    have ht : Aᵀ = A := by simpa using hA
    simp [M,ht]
  have he : 0 ≤ hM.eigenvalues := by
    intro i
    let v : V → ℝ := ⇑(hM.eigenvectorBasis i)
    have hne : v ≠ 0 := by
      intro hv
      apply hM.eigenvectorBasis.toBasis.ne_zero i
      ext j
      exact congrFun hv j
    have hmv : M *ᵥ v = (hM.eigenvalues i) • v := hM.mulVec_eigenvectorBasis i
    change (c • 1 - A) *ᵥ v = (hM.eigenvalues i) • v at hmv
    rw [sub_mulVec,smul_mulVec,one_mulVec] at hmv
    have hAv : A *ᵥ v = (c - hM.eigenvalues i) • v := by
      funext j
      have hj := congrFun hmv j
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hj ⊢
      linarith
    change 0 ≤ hM.eigenvalues i
    linarith only [h _ _ hne hAv]
  have hPSD : M.PosSemidef := (hM.posSemidef_iff_eigenvalues_nonneg).2 he
  have hp : 0 ≤ f ⬝ᵥ (M *ᵥ f) := by simpa using hPSD.dotProduct_mulVec_nonneg f
  have hn : f ⬝ᵥ f = sqNorm f := by simp [dotProduct,sqNorm,pow_two]
  rw [show M = c • 1 - A from rfl,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,hn,smul_eq_mul] at hp
  linarith

#print axioms real_spectral_upper

end FixedDegree
