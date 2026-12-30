import NT.AlgebraicComplexity.MultiplicationLength.Circuit

namespace KruskalLength

open Finset
open scoped BigOperators

/-- Compress the first index, with the rows of T specifying the restriction. -/
noncomputable def compress {ι κ Ω μ : Type*} [Fintype ι]
    (A : ι → κ → Ω → ℝ) (T : μ → ι → ℝ) (i : μ) (j : κ) (k : Ω) : ℝ :=
  ∑ a, T i a * A a j k

/-- The minimum over all real full-row-rank matrices in the printed claim. -/
noncomputable def restrictionLength {ι κ Ω μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] (A : ι → κ → Ω → ℝ) : ℕ :=
  sInf {n | ∃ T : μ → ι → ℝ, LinearIndependent ℝ T ∧
    lengthScore (arrayOutput (compress A T))=n}

/-- Kruskal (1977), p. 110, without the first-mode nondegeneracy hypothesis. -/
def PrintedConjecture : Prop :=
  ∀ I J K M : ℕ, 0 < J → 0 < K → 0 < M → M < I → ∀ A : Fin I → Fin J → Fin K → ℝ,
    restrictionLength (μ := Fin M) A+(I-M) ≤ lengthScore (arrayOutput A)

theorem restrictionLength_eq_zero_of_compress_zero {ι κ Ω μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] {A : ι → κ → Ω → ℝ} {T : μ → ι → ℝ}
    (hT : LinearIndependent ℝ T) (h : compress A T = 0) :
    restrictionLength (μ := μ) A=0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨T,hT,?_⟩
  rw [h]
  have hz : arrayOutput (0 : μ → κ → Ω → ℝ)=0 := by funext i; simp [arrayOutput]
  rw [hz,lengthScore_zero]

#print axioms restrictionLength_eq_zero_of_compress_zero

end KruskalLength
