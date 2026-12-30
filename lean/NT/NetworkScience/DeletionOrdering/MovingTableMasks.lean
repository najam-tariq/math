import NT.NetworkScience.DeletionOrdering.HypergeometricMoving
import NT.NetworkScience.DeletionOrdering.InternalObservables
import NT.NetworkScience.DeletionOrdering.EmpiricalConcentration

open Filter Finset
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section
namespace Match

open SubsetSample

variable {A I L : Type*} [Fintype A] [DecidableEq I] [Fintype L] [DecidableEq L]
  (color : A→I) (M : I→I→ℕ) (i : I)

def tableMaskProbability (e : L ↪ Row color i) (mask : L→Bool) : ℝ :=
  FiniteAverage.mean (fun p : Full color M =>
    if readMask e (rowInternal p i)=mask then 1 else 0)

lemma tableMaskProbability_eq [Nonempty (Full color M)] (e : L ↪ Row color i) (mask : L→Bool)
    (hk : yesCount mask ≤ M i i) :
    tableMaskProbability color M i e mask =
      patternRatio (Fintype.card (Row color i)) (M i i) (yesCount mask) (noCount mask) := by
  unfold tableMaskProbability FiniteAverage.mean
  have he := row_uniform_expectation (color := color) (M := M) i
    (fun S => if agrees (yesLabels e mask) (noLabels e mask) S.1 then (1:ℝ) else 0)
  simp only [agrees_iff_readMask] at he
  refine he.trans ?_
  have hh := subsetPatternProbability_eq_sum e mask (M i i)
  simp only [agrees_iff_readMask] at hh
  refine hh.symm.trans ?_
  rw [subset_pattern_eq _ _ hk]

def tableObservable (e : L ↪ Row color i) (g : (L→Bool)→ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Full color M => g (readMask e (rowInternal p i)))

lemma tableObservable_eq_sum (e : L ↪ Row color i) (g : (L→Bool)→ℝ) :
    tableObservable color M i e g =
      ∑ mask, tableMaskProbability color M i e mask * g mask := by
  unfold tableObservable tableMaskProbability FiniteAverage.mean
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  symm
  simp [ite_mul]

/-- Observables of fixed distinct row labels converge to the iid mask
law for moving incidence tables, with no assumption that the table
entries are exactly linear in size. The proof applies simultaneously
to multiple named vertices via disjoint label embeddings. -/
theorem tableObservable_moving
    {A : ℕ→Type*} [∀ n, Fintype (A n)] {I L : Type*} [DecidableEq I] [Fintype L] [DecidableEq L]
    (color : ∀ n, A n→I) (M : ℕ→I→I→ℕ) [∀ n, Nonempty (Full (color n) (M n))]
    (i : I) (e : ∀ n : ℕ, L ↪ Row (color n) i)
    (p q : ℝ) (hp : 0<p) (hpq : p<q)
    (hle : ∀ᶠ n in atTop, M n i i ≤ Fintype.card (Row (color n) i))
    (hK : Tendsto (fun n : ℕ => (M n i i:ℝ)/(n:ℝ)) atTop (𝓝 p))
    (hN : Tendsto (fun n : ℕ => (Fintype.card (Row (color n) i):ℝ)/(n:ℝ)) atTop (𝓝 q))
    (g : (L→Bool)→ℝ) :
    Tendsto (fun n => tableObservable (color n) (M n) i (e n) g) atTop
      (𝓝 (iidExpectation (p/q) g)) := by
  simp only [tableObservable_eq_sum,iidExpectation,bernoulliWeight_eq_powers]
  apply tendsto_finset_sum
  intro mask _
  apply Tendsto.mul_const
  have hh := patternRatio_moving (fun n => Fintype.card (Row (color n) i)) (fun n => M n i i)
    (yesCount mask) (noCount mask) p q hp hpq hle hK hN
  apply hh.congr'
  filter_upwards [eventually_le_of_ratio_pos (fun n => M n i i) p hp hK (yesCount mask)] with n hn
  exact (tableMaskProbability_eq (color n) (M n) i (e n) mask hn).symm

#print axioms tableObservable_moving

end Match
end
end Newman
