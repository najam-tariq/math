import NT.NetworkScience.CascadeWindows.ModelBridge

open Finset
open scoped Function

namespace Watts

section FiniteCascade

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def activeCount (A : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ A).card

/-- Both versions leave unseeded isolated vertices inactive. Other inactive
vertices join in the next round exactly when their threshold is met. -/
noncomputable def fractionalStep (φ : V → ℝ) (A : Finset V) : Finset V := by
  classical
  exact A ∪ univ.filter (fun v => 0 < G.degree v ∧
    φ v ≤ (activeCount G A v : ℝ)/(G.degree v : ℝ))

noncomputable def integerStep (φ : V → ℝ) (A : Finset V) : Finset V := by
  classical
  exact A ∪ univ.filter (fun v => 0 < G.degree v ∧
    strictThreshold (G.degree v) (φ v) < (activeCount G A v : ℤ))

theorem threshold_steps_equal (φ : V → ℝ) (A : Finset V) :
    fractionalStep G φ A = integerStep G φ A := by
  classical
  ext v
  simp only [fractionalStep,integerStep,mem_union,mem_filter,mem_univ,true_and]
  by_cases h : 0 < G.degree v
  · simp only [h,true_and,strictThreshold_activation h]
  · simp [h]

theorem cascade_rules_equal (φ : V → ℝ) (seed : V) (t : ℕ) :
    (fractionalStep G φ)^[t] ({seed} : Finset V) =
      (integerStep G φ)^[t] ({seed} : Finset V) := by
  rw [show fractionalStep G φ = integerStep G φ from funext (threshold_steps_equal G φ)]

theorem fractional_inflation (φ : V → ℝ) (A : Finset V) :
    A ⊆ fractionalStep G φ A := by
  classical
  exact Finset.subset_union_left

theorem finite_cascade_stabilizes (φ : V → ℝ) (seed : V) :
    ∃ t ≤ Fintype.card V,
      (fractionalStep G φ)^[t+1] ({seed} : Finset V) =
        (fractionalStep G φ)^[t] ({seed} : Finset V) := by
  classical
  let A (t : ℕ) := (fractionalStep G φ)^[t] ({seed} : Finset V)
  change ∃ t ≤ Fintype.card V, A (t+1) = A t
  by_contra! h
  have hinc (t : ℕ) (ht : t ≤ Fintype.card V) : (A t).card < (A (t+1)).card := by
    apply Finset.card_lt_card
    have hsub : A t ⊆ A (t+1) := by
      change ((fractionalStep G φ)^[t]) {seed} ⊆ ((fractionalStep G φ)^[t+1]) {seed}
      rw [Function.iterate_succ_apply']
      exact fractional_inflation G φ _
    exact hsub.ssubset_of_ne (h t ht).symm
  have hbound (t : ℕ) (ht : t ≤ Fintype.card V+1) : t ≤ (A t).card := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hi := hinc t (by omega)
      have hj := ih (by omega)
      omega
  have he := hbound (Fintype.card V+1) le_rfl
  have hz : (A (Fintype.card V+1)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

end FiniteCascade

#print axioms cascade_rules_equal
#print axioms finite_cascade_stabilizes

end Watts
