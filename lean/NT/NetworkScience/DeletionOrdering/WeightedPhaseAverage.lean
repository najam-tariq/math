import NT.NetworkScience.DeletionOrdering.NewmanWeightedConcentration
import NT.NetworkScience.DeletionOrdering.UniformLaw

open Finset Filter
open scoped BigOperators Classical Topology

namespace Newman
noncomputable section
namespace Match

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]

def weightedTableMean (color : A→I) (E : I→I→ℝ) (f : (I→I→ℕ)→ℝ) : ℝ :=
  (∑ M ∈ feasibleTables color, unnormalizedTableMass color E M*f M) /
    ∑ M ∈ feasibleTables color, unnormalizedTableMass color E M

/-- Averaging a conditional test over the table law is exactly the
weighted test over the labeled matchings of Eq. (29). -/
theorem weightedTableMean_eq (color : A→I) (E : I→I→ℝ)
    (hsym : ∀ i j,E i j=E j i) (hpos : ∀ i j,0 ≤ E i j) (f : Bare A→ℝ) :
    weightedTableMean color E
      (fun M => FiniteAverage.mean (fun p : Full color M => f ((conditionedTableEquiv color M).symm p).1)) =
      (∑ p, edgeWeight color E p*f p)/(∑ p,edgeWeight color E p) := by
  unfold weightedTableMean
  rw [eq29_total_weight color E hsym hpos,eq29_table_decomposition color E hsym hpos f]
  have hden : ∑ M ∈ feasibleTables color, unnormalizedTableMass color E M =
      ∑ M ∈ feasibleTables color, tableWeight E M*(Fintype.card (Full color M):ℝ) := by
    simp only [unnormalizedTableMass,mul_comm]
  rw [hden]
  congr 1
  apply Finset.sum_congr rfl
  intro M hM
  letI : Nonempty (Full color M) := feasible_nonempty color hM
  have hc : (Fintype.card (Full color M):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e := conditionedTableEquiv color M
  have he : (∑ p : Full color M, f (e.symm p).1) =
      ∑ p ∈ Finset.univ.filter (fun p : Bare A => incidenceTable color p=M), f p := by
    rw [Finset.sum_subtype (p := fun p : Bare A => incidenceTable color p=M) _
      (fun _ => by simp) f]
    exact e.symm.sum_comp (fun q : {p : Bare A // incidenceTable color p=M} => f q.1)
  unfold unnormalizedTableMass FiniteAverage.mean
  change (Fintype.card (Full color M):ℝ)*tableWeight E M*
    ((∑ p : Full color M, f (e.symm p).1)/(Fintype.card (Full color M):ℝ)) = _
  rw [he]
  field_simp

lemma weightedTableMean_nonneg (color : A→I) (E : I→I→ℝ) (f : (I→I→ℕ)→ℝ)
    (h : ∀ M ∈ feasibleTables color,0 ≤ f M) :
    0 ≤ weightedTableMean color E f :=
  div_nonneg (Finset.sum_nonneg fun M hM => mul_nonneg (tableMass_nonneg color E M) (h M hM))
    (Finset.sum_nonneg fun M _ => tableMass_nonneg color E M)

/-- If a bounded conditional failure probability is small on good
tables, then the weighted failure is at most that bound plus the
probability of the omitted bad tables. -/
theorem weightedTableMean_le_bad (color : A→I) (E : I→I→ℝ)
    (he : ∀ i j,0<E i j) (M₀ : I→I→ℕ) (p₀ : Full color M₀)
    (f : (I→I→ℕ)→ℝ) (bad : (I→I→ℕ)→Prop) (b : ℝ) (hb : 0 ≤ b)
    (hle : ∀ M ∈ feasibleTables color,f M ≤ 1)
    (hgood : ∀ M ∈ feasibleTables color, ¬bad M → f M ≤ b) :
    weightedTableMean color E f ≤ b+weightedTableProbability color E bad := by
  let w := unnormalizedTableMass color E
  let S := feasibleTables color
  have hpos : 0<∑ M ∈ S, w M := (tableMass_pos color E M₀ he p₀).trans_le
    (Finset.single_le_sum (fun M _ => tableMass_nonneg color E M) (feasible_of_full color p₀))
  unfold weightedTableMean weightedTableProbability
  change (∑ M ∈ S,w M*f M)/(∑ M ∈ S,w M) ≤ b+(∑ M ∈ S.filter bad,w M)/(∑ M ∈ S,w M)
  apply (div_le_iff₀ hpos).2
  rw [add_mul,div_mul_cancel₀ _ hpos.ne',Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro M hM
  by_cases h : bad M
  · rw [if_pos h]
    calc
      _ ≤ w M*1 := mul_le_mul_of_nonneg_left (hle M hM) (tableMass_nonneg _ _ _)
      _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_left (mul_nonneg hb (tableMass_nonneg _ _ _))
  · rw [if_neg h,add_zero,mul_comm b]
    exact mul_le_mul_of_nonneg_left (hgood M hM h) (tableMass_nonneg _ _ _)

#print axioms weightedTableMean_eq
#print axioms weightedTableMean_le_bad

end Match
end
end Newman
