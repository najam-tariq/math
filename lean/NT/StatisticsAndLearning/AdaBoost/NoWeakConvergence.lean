import NT.StatisticsAndLearning.AdaBoost.WeakLimit
import NT.StatisticsAndLearning.AdaBoost.Statement

open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace Breiman

theorem bounded_polynomial_on_orbit : ∃ C : ℝ, 0 < C ∧
    ∀ n, |polynomialObservable (trajectory n)| ≤ C := by
  have h := Metric.tendsto_nhds.mp signal_tendsto 1 (by norm_num : (0 : ℝ)<1)
  rcases eventually_atTop.mp h with ⟨m,hm⟩
  let C : ℝ := 3+∑ k ∈ range m, |middleSignal k|
  have hn : 0 ≤ ∑ k ∈ range m, |middleSignal k| := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < C := by dsimp [C]; linarith
  have hs (k : ℕ) : |middleSignal k| ≤ C := by
    by_cases hk : m ≤ k
    · have ht := hm k hk
      rw [Real.dist_eq,abs_lt] at ht
      rw [abs_le]
      dsimp [C]
      constructor <;> linarith [ht.1,ht.2]
    · have hi := single_le_sum (f := fun k => |middleSignal k|)
        (fun i _ => abs_nonneg _) (mem_range.mpr (lt_of_not_ge hk))
      dsimp [C]
      linarith
  refine ⟨C,hp,?_⟩
  intro n
  obtain h | h : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  · rw [h,signal_even,abs_zero]
    exact hp.le
  · rw [h,signal_odd,abs_mul]
    have he : |2*positiveBatch (n/2)-1|=1 := by
      unfold positiveBatch
      split <;> norm_num
    rw [he,one_mul]
    exact hs _

theorem no_full_empirical_weak_limit (μ : Measure State) : ¬ EmpiricalLimit μ id := by
  intro h
  obtain ⟨C,hc,hC⟩ := bounded_polynomial_on_orbit
  let f (w : State) : ℝ := max (-1) (min 1 (polynomialObservable w/C))
  have hf : Continuous f :=
    continuous_const.max (continuous_const.min (polynomialObservable_continuous.div_const _))
  have hb (w : State) : |f w| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have he (n : ℕ) : f (trajectory n) = polynomialObservable (trajectory n)/C := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hC n)
    dsimp only [f]
    rw [min_eq_right ((div_le_iff₀ hc).mpr (by simpa using h₂)),
      max_eq_right ((le_div_iff₀ hc).mpr (by simpa using h₁))]
  have havg (n : ℕ) : C*average f n = empirical n := by
    unfold average empirical
    simp only [he,← sum_div]
    field_simp [hc.ne']
  have ht := (h.2 f hf hb).const_mul C
  apply polynomial_average_diverges
  exact ⟨_,by simpa only [id_eq,havg] using ht⟩

#print axioms no_full_empirical_weak_limit

end Breiman
