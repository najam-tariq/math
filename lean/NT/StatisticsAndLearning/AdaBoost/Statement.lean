import NT.StatisticsAndLearning.AdaBoost.Empirical

open Finset Filter
open scoped BigOperators Topology Function

namespace Breiman

/-- A fixed class, fixed training labels and test predictions, and a
deterministic learner depending only on the current training weights. -/
structure Problem (X Y H : Type) where
  label : X → Bool
  predictTrain : H → X → Bool
  predictTest : H → Y → Bool
  learner : (X → ℝ) → H

namespace Problem

variable {X Y H : Type} [Fintype X]

noncomputable def error (P : Problem X Y H) (w : X → ℝ) (h : H) : ℝ :=
  ∑ x : X, if P.predictTrain h x != P.label x then w x else 0

noncomputable def uniform : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)

noncomputable def update (P : Problem X Y H) (w : X → ℝ) : X → ℝ :=
  let h := P.learner w
  reweight w (fun x => P.predictTrain h x != P.label x) (P.error w h)

noncomputable def orbit (P : Problem X Y H) (t : ℕ) : X → ℝ :=
  P.update^[t] uniform

def admissible (P : Problem X Y H) : Prop :=
  (∀ w : X → ℝ, ∀ h : H, P.error w (P.learner w) ≤ P.error w h) ∧
    ∀ t, let w := P.orbit t
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    0 < P.error w (P.learner w) ∧ P.error w (P.learner w) < 1/2

noncomputable def eq10 (P : Problem X Y H) (x : Y) (j : Bool) (n : ℕ) : ℝ :=
  (∑ t ∈ range n,
    if P.predictTest (P.learner (P.orbit t)) x = j
    then Q (P.error (P.orbit t) (P.learner (P.orbit t))) else 0) /
  (∑ t ∈ range n, Q (P.error (P.orbit t) (P.learner (P.orbit t))))

end Problem

/-- Convergence of Eq. (10), the consequence of the conjectured ergodic
weight law in §7. The class is finite and its learner is deterministic
and exactly optimal, and rounds start from the uniform distribution. -/
def VoteConjecture : Prop :=
  ∀ (X Y H : Type) [Fintype X] [Nonempty X] [Fintype H] (P : Problem X Y H),
    P.admissible → ∀ x : Y, ∀ j : Bool, ∃ v : ℝ, Tendsto (P.eq10 x j) atTop (𝓝 v)

noncomputable def exampleProblem : Problem Training Unit Learner where
  label := trainTruth
  predictTrain := fun h x => predicts h (.train x)
  predictTest := fun h _ => predicts h .test
  learner := chooseLearner

theorem example_size : Fintype.card Training = 64 ∧ Fintype.card Learner = 12 := by
  norm_num [Training,Learner,Fintype.card_prod]

theorem example_error (w : Training → ℝ) (h : Learner) :
    exampleProblem.error w h = weightedError w h := rfl

theorem example_learner (w : Training → ℝ) : exampleProblem.learner w = chooseLearner w := rfl

theorem example_test (h : Learner) (x : Unit) :
    exampleProblem.predictTest h x = predicts h .test := rfl

theorem example_orbit (t : ℕ) : exampleProblem.orbit t = trajectory t := by
  have h : (Problem.uniform : Training → ℝ) = initial := by
    funext i
    norm_num [Problem.uniform,initial,example_size.1]
  unfold Problem.orbit trajectory
  rw [h]
  rfl

theorem example_admissible : exampleProblem.admissible := by
  refine ⟨fun w h => optimalLearner w h,?_⟩
  intro t
  change (∀ i, 0 < exampleProblem.orbit t i) ∧ (∑ i, exampleProblem.orbit t i) = 1 ∧
    0 < exampleProblem.error (exampleProblem.orbit t) _ ∧ exampleProblem.error (exampleProblem.orbit t) _ < 1/2
  simp only [example_orbit,example_error,example_learner,example_test]
  have ht : t%2=0 ∨ t%2=1 := by omega
  rcases ht with h | h
  · have he : t=2*(t/2) := by omega
    rw [he,error_even,trajectory_even]
    exact ⟨joint_pos _ _,joint_sum _ _,(error_bound _).1,
      (error_bound _).2.trans (by linarith [pStar_range.2])⟩
  · have he : t=2*(t/2)+1 := by omega
    rw [he,error_odd,trajectory_odd]
    split <;> exact ⟨joint_pos _ _,joint_sum _ _,(error_bound _).1,
      (error_bound _).2.trans (by linarith [pStar_range.2])⟩

theorem example_eq10 : exampleProblem.eq10 () true = vote := by
  funext n
  unfold Problem.eq10 vote
  simp only [example_orbit,example_error,example_learner,example_test]

theorem vote_conjecture_false : ¬ VoteConjecture := by
  intro hc
  obtain ⟨v,hv⟩ := hc Training Unit Learner exampleProblem example_admissible () true
  rw [example_eq10] at hv
  exact vote_diverges ⟨v,hv⟩

theorem polynomialObservable_continuous : Continuous polynomialObservable := by
  have h₀ (s : Bool) (i : Item) : Continuous (fun w => marginal w s i) := by
    cases s
    · simpa only [marginal,Bool.false_eq_true,if_false] using
        (continuous_finset_sum (s := (univ : Finset Item))
          (fun j _ => (continuous_apply (i,j) : Continuous (fun w : Training → ℝ => w (i,j)))))
    · simpa only [marginal,if_true] using
        (continuous_finset_sum (s := (univ : Finset Item))
          (fun j _ => (continuous_apply (j,i) : Continuous (fun w : Training → ℝ => w (j,i)))))
  have ha (s : Bool) (g : Label) : Continuous (fun w => aggregate w s g) := by
    unfold aggregate
    apply continuous_finset_sum
    intro i _
    by_cases h : group i=some g
    · simpa only [if_pos h] using h₀ s i
    · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : Training → ℝ => (0 : ℝ)))
  unfold polynomialObservable cross
  fun_prop

theorem polynomial_average_diverges : ¬ ∃ L : ℝ, Tendsto empirical atTop (𝓝 L) := by
  intro ⟨L,h⟩
  have h₂ : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  have he := tendsto_nhds_unique (h.comp (h₂.comp cuts_even_atTop)) empirical_even_limit
  have ho := tendsto_nhds_unique (h.comp (h₂.comp cuts_odd_atTop)) empirical_odd_limit
  linarith

theorem no_continuous_empirical_convergence : ¬ ∀ f : (Training → ℝ) → ℝ, Continuous f →
    ∃ L : ℝ, Tendsto (fun n : ℕ => (∑ t ∈ range n, f (exampleProblem.orbit t))/(n : ℝ)) atTop (𝓝 L) := by
  intro h
  obtain ⟨l,hl⟩ := h polynomialObservable polynomialObservable_continuous
  simp only [example_orbit] at hl
  change Tendsto empirical _ _ at hl
  exact polynomial_average_diverges ⟨l,hl⟩

#print axioms vote_conjecture_false
#print axioms no_continuous_empirical_convergence

end Breiman
