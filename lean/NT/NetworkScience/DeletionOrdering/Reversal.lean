import NT.NetworkScience.DeletionOrdering.Protocols

open Set Finset
open scoped BigOperators

namespace Newman
noncomputable section

def randomPlusCut : Chance := ⟨2/5, by norm_num, by norm_num⟩
def randomMinusCut : Chance := ⟨3/5, by norm_num, by norm_num⟩
def targetMinusCut : Chance := ⟨27/1780, by norm_num, by norm_num⟩
def targetPlusCut : Chance := ⟨85/1780, by norm_num, by norm_num⟩
def trial : Chance := ⟨1/1000, by norm_num, by norm_num⟩

lemma targeted_minus_values (i : Type3) :
    (targeted targetMinusCut i:ℝ) = ![1,1,1/10] i := by
  fin_cases i <;> norm_num [targeted,targetMinusCut,clampChance,above,vertex,max_def,min_def]

lemma targeted_plus_values (i : Type3) :
    (targeted targetPlusCut i:ℝ) = ![1,9/10,0] i := by
  fin_cases i <;> norm_num [targeted,targetPlusCut,clampChance,above,vertex,max_def,min_def]

lemma random_plus_zero : giantMass plusKernel (uniform randomPlusCut) = 0 := by
  apply giantMass_eq_zero_of_rows
  intro i _
  have ht (j : Type3) :
      plusKernel.entry i j ≤ (26/25)*marginal j := by
    have hh := div_le_div_of_nonneg_right (plus_entry_bound i j) (marginal_pos i).le
    change assortative i j / marginal i ≤ _
    convert hh using 1
    unfold independent
    field_simp [(marginal_pos i).ne'] <;> ring
  have hP : plusKernel.rowMean excess (uniform randomPlusCut) i ≤ (26/25)*(3/5)*mean := by
    unfold Kernel.rowMean mean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    change ((plusKernel.entry i j)*(1-2/5))*(excess j:ℝ) ≤ _
    calc
      _ ≤ (26/25*marginal j*(1-2/5))*(excess j:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ht j) (by norm_num))
          (Nat.cast_nonneg _)
      _ = _ := by ring
  exact hP.trans_lt (by norm_num [mean_value])

lemma random_minus_positive : 0 < giantMass minusKernel (uniform randomMinusCut) := by
  apply giantMass_pos_of_trial _ _ 2 (by norm_num [uniform,randomMinusCut]) trial (by norm_num [trial])
  norm_num [minusKernel,mixingKernel,uniform,randomMinusCut,success,trial,excess,disassortative,
    minusNumerator,marginal,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma target_minus_zero : giantMass minusKernel (targeted targetMinusCut) = 0 := by
  apply giantMass_eq_zero_of_rows
  intro i hi
  fin_cases i <;> norm_num [Kernel.rowMean,minusKernel,mixingKernel,Fin.sum_univ_three,excess,
    disassortative,minusNumerator,marginal,targeted_minus_values,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at *

lemma target_plus_positive : 0 < giantMass plusKernel (targeted targetPlusCut) := by
  apply giantMass_pos_of_trial _ _ 1 (by norm_num [targeted_plus_values]) trial (by norm_num [trial])
  norm_num [plusKernel,mixingKernel,targeted_plus_values,success,trial,excess,assortative,
    plusNumerator,marginal]

/-- The ordering of the actual loss thresholds in the degree-resolved
generating-function model, for the same two Eq. (35) endpoints. -/
theorem branching_threshold_reversal :
    lossThreshold minusKernel targeted ≤ (27:ℝ)/1780 ∧
    (85:ℝ)/1780 ≤ lossThreshold plusKernel targeted ∧
    lossThreshold plusKernel uniform ≤ (2:ℝ)/5 ∧
    (3:ℝ)/5 ≤ lossThreshold minusKernel uniform ∧
    lossThreshold minusKernel targeted < lossThreshold plusKernel targeted ∧
    lossThreshold plusKernel uniform < lossThreshold minusKernel uniform := by
  have ha := lossThreshold_le minusKernel targeted targeted_anti targetMinusCut target_minus_zero.le
  have hb := le_lossThreshold plusKernel targeted targetPlusCut target_plus_positive
  have hc := lossThreshold_le plusKernel uniform uniform_anti randomPlusCut random_plus_zero.le
  have hd := le_lossThreshold minusKernel uniform randomMinusCut random_minus_positive
  exact ⟨ha,hb,hc,hd,ha.trans_lt ((by norm_num : (27:ℝ)/1780 < 85/1780).trans_le hb),
    hc.trans_lt ((by norm_num : (2:ℝ)/5 < 3/5).trans_le hd)⟩

/-- Exact same-family reversal at the maximal positive branches of
Newman's giant-component equation, with explicit scope. -/
theorem newman_generating_function_counterexample :
    jointLaw disassortative ∧ jointLaw assortative ∧
    pearson disassortative < 0 ∧ 0 < pearson assortative ∧
    mixingLine (pearson disassortative) = disassortative ∧
    mixingLine (pearson assortative) = assortative ∧
    (∀ r : Chance, ∑ i, vertex i*(1-(targeted r i:ℝ)) = (r:ℝ)) ∧
    (∀ r : Chance, ∑ i, vertex i*(1-(uniform r i:ℝ)) = (r:ℝ)) ∧
    lossThreshold minusKernel targeted < lossThreshold plusKernel targeted ∧
    lossThreshold plusKernel uniform < lossThreshold minusKernel uniform :=
  ⟨disassortative_law,assortative_law,by norm_num [pearson_minus],by norm_num [pearson_plus],
    minus_on_line,plus_on_line,targeted_removed,uniform_removed,
    branching_threshold_reversal.2.2.2.2⟩

#print axioms branching_threshold_reversal
#print axioms newman_generating_function_counterexample

end
end Newman
