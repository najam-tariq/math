import NT.NetworkScience.CascadeWindows.BranchingPMF

open scoped ENNReal

namespace Watts

/-- Finite iteration of a transition law. Absorbing states can be
represented by a point mass at the same state. -/
noncomputable def queueLaw {S : Type*} (P : S → PMF S) : ℕ → S → PMF S
  | 0, a => PMF.pure a
  | n+1, a => (P a).bind (queueLaw P n)

/-- Iterating a pointwise one-step power bound gives the same bound
for any finite horizon, including an exploration stopped at empty. -/
theorem queueLaw_power_bound {S : Type*} (P : S → PMF S) (q : S → ℕ) (s : ℝ≥0∞)
    (h : ∀ a, pmfAvg (P a) (fun x => s^q x) ≤ s^q a)
    (n : ℕ) (a : S) :
    pmfAvg (queueLaw P n a) (fun x => s^q x) ≤ s^q a := by
  induction n generalizing a with
  | zero => simp [queueLaw,pmfAvg_pure]
  | succ n ih =>
    rw [queueLaw,pmfAvg_bind]
    refine le_trans ?_ (h a)
    exact ENNReal.tsum_le_tsum (fun x => mul_le_mul' le_rfl (ih x))

/-- At an empty queue the decreasing power is one. Consequently the
probability of being empty at the horizon is at most the initial
power. If empty states are absorbing, this also bounds the chance of
having hit empty at any earlier step. -/
theorem queueLaw_empty_bound {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → PMF S) (q : S → ℕ) (s : ℝ≥0∞)
    (h : ∀ a, pmfAvg (P a) (fun x => s^q x) ≤ s^q a)
    (n : ℕ) (a : S) :
    (queueLaw P n a).toMeasure {x | q x = 0} ≤ s^q a := by
  rw [PMF.toMeasure_apply_eq_tsum]
  refine le_trans ?_ (queueLaw_power_bound P q s h n a)
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : q x = 0 <;> simp [hx]

#print axioms queueLaw_power_bound
#print axioms queueLaw_empty_bound

end Watts
