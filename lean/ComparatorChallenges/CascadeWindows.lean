/- Frozen reference for family 028. Keep separate from the candidate import graph. -/
import NT.NetworkScience.CascadeWindows.Windows
import NT.NetworkScience.CascadeWindows.ManyWindows
import NT.NetworkScience.CascadeWindows.Activation
import NT.NetworkScience.CascadeWindows.DegreeCriterion
import NT.NetworkScience.CascadeWindows.WattsOffspring
import NT.NetworkScience.CascadeWindows.ShortPathCollision
import NT.NetworkScience.CascadeWindows.MarkedGraphLaw
import NT.NetworkScience.CascadeWindows.EdgeCounts
import NT.NetworkScience.CascadeWindows.FiniteCascadeRegimes
import NT.NetworkScience.CascadeWindows.CascadeMeasurability
import NT.NetworkScience.CascadeWindows.CappedReveal
import NT.NetworkScience.CascadeWindows.RevealMarkedHistory
import NT.NetworkScience.CascadeWindows.SupercriticalDrift
import NT.NetworkScience.CascadeWindows.StoppedQueueLaw
import NT.NetworkScience.CascadeWindows.GraphQueue
import NT.NetworkScience.CascadeWindows.QueueHistory
import NT.NetworkScience.CascadeWindows.QueuePools
import NT.NetworkScience.CascadeWindows.SupercriticalCascade

namespace Watts

theorem main_counterexample :
    ¬ TwoOrNoneConjecture ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < witnessLaw.density t) ∧
    ∃ x : Fin 4 → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
      (∀ t, 0 < t → (eq5LHS witnessLaw t=t ↔ ∃ i, t=x i)) ∧
      (∀ i, deriv (fun t => eq5LHS witnessLaw t-t) (x i) ≠ 0) ∧
      ∀ t, 0 < t → (1 < response witnessLaw t ↔
        t ∈ Set.Ioo (x 0) (x 1) ∪ Set.Ioo (x 2) (x 3)) := by
  obtain ⟨x,hm,hp,hr,hs,hw⟩ := two_windows
  refine ⟨two_or_none_false,fun _ ht => density_positive ht.1,x,hm,hp,hr,?_,hw⟩
  intro i
  exact eq5_residual_simple _ (hp i) ((hr _ (hp i)).mpr ⟨i,rfl⟩) (hs i)

/-- The complete equation-level result in the Watts dossier. -/
theorem equation_results :
    ¬ TwoOrNoneConjecture ∧ HasExactlyWindows witnessLaw 2 ∧
    ∀ r : ℕ, 0 < r → ∃ L : Law,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L.density t) ∧ HasExactlyWindows L r := by
  obtain ⟨hfalse,_,x,hm,hp,he,hd,hw⟩ := main_counterexample
  refine ⟨hfalse,⟨x,hm,hp,he,hd,?_⟩,arbitrary_windows⟩
  intro z hz
  rw [hw z hz]
  constructor
  · rintro (h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨j,h⟩
    fin_cases j
    · exact Or.inl h
    · exact Or.inr h

/-- The Watts dossier: the exact transition counterexample, every
prescribed finite number of simple-root windows, and the strict
regimes of the original finite single-seed dynamics. -/
theorem complete_result :
    ¬ TwoOrNoneConjecture ∧ HasExactlyWindows witnessLaw 2 ∧
    (∀ r : ℕ, 0 < r → ∃ L : Law,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L.density t) ∧ HasExactlyWindows L r) ∧
    SingleSeedCascadeRegimes := by
  obtain ⟨hfalse,htwo,hall⟩ := equation_results
  exact ⟨hfalse,htwo,hall,watts_finite_cascade_regimes⟩

#print axioms complete_result
#print axioms equation_results
#print axioms main_counterexample

end Watts
