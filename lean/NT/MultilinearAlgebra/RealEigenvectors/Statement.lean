import NT.Shared.Qi

open scoped BigOperators

namespace Qi

/-- Conjecture 5, using the real version of equation (2). -/
def Conjecture5 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ A : RealTensor (k+1) n, Supersymmetric A →
    ∃ x : Fin n → (Fin n → ℝ), LinearIndependent ℝ x ∧ ∀ i, Eigenvector ℝ A (x i)

/-- A proper subspace containing all real H-eigenvectors suffices to
refute Conjecture 5. This reduction also applies when the order is even. -/
theorem refute_conjecture5_of_subspace {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {A : RealTensor (k+1) n} (hs : Supersymmetric A) (S : Submodule ℝ (Fin n → ℝ))
    (hS : S ≠ ⊤) (h : ∀ x, Eigenvector ℝ A x → x ∈ S) : ¬ Conjecture5 := by
  intro hc
  obtain ⟨x,hli,he⟩ := hc k n hk hn A hs
  have htop : Submodule.span ℝ (Set.range x) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span ℝ (Set.range x) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h _ (he i))
  rw [htop] at hle
  exact hS (top_unique hle)

end Qi
