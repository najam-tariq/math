import NT.NetworkScience.DeletionOrdering.MatchingPath
import NT.NetworkScience.DeletionOrdering.Reversal

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Pairing

def subcriticalRetention (plus : Bool) : Type3→Chance :=
  if plus then uniform randomPlusCut else targeted targetMinusCut

def endpointTable (plus : Bool) : Table := if plus then assortative else disassortative

lemma subcritical_row_slack (plus : Bool) (i : Type3) (hi : excess i ≠ 0) :
    (∑ j : Type3, (endpointTable plus i j/marginal i + 1/1000) *
      ((subcriticalRetention plus j:ℝ)*(excess j:ℝ))) ≤ (9:ℝ)/10 := by
  cases plus <;> fin_cases i <;>
    norm_num [endpointTable,subcriticalRetention,uniform,randomPlusCut,targeted_minus_values,
      marginal,excess,disassortative,assortative,plusNumerator,minusNumerator,
      Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at *

theorem finite_class_upper (plus : Bool) {n B : ℕ} (hn : B<n)
    (H : Match.History (stubColor (n := n)) (poolCounts plus n))
    {a : Stub n} (ha : a ∉ H.locked) (hB : H.locked.card ≤ B) (j : Type3) :
    ((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion ≤ endpointTable plus (stubColor a) j/marginal (stubColor a)+1/1000 := by
  letI : DecidableEq (Stub n) := Classical.decEq _
  let i := stubColor a
  have hfree : a ∈ H.freeType i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,rfl⟩
  have hab := finite_matching_class_error plus (show n ≠ 0 by omega) H hfree j
  have hfree_card := H.freeType_card i
  rw [fullType_card] at hfree_card
  have hd := (H.lockedType_card_le i).trans hB
  have hRN := Nat.mul_le_mul_right n (rowRate_lower i)
  have hn' : B ≤ rowRate i*n := by omega
  have hlow : (15000:ℝ)*(n:ℝ)-B ≤ ((H.freeType i).card:ℝ) := by
    have hc : 15000*n-B ≤ (H.freeType i).card := by omega
    have hb' : B ≤ 15000*n := by omega
    exact_mod_cast hc
  have hsize : 0 < (15000:ℝ)*(n:ℝ)-B := by
    have hh : (B:ℝ)<(n:ℝ) := Nat.cast_lt.mpr hn
    linarith
  have hden := hsize.trans_le hlow
  have hquot : ((H.lockedType i).card:ℝ)/(H.freeType i).card ≤ 1/1000 := by
    apply (div_le_iff₀ hden).2
    have hd' : ((H.lockedType i).card:ℝ) ≤ (B:ℝ) := Nat.cast_le.mpr hd
    have hn' : (B:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hn.le
    have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith
  have hab' := (abs_le.mp (hab.trans hquot)).2
  change ((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion -
      endpointTable plus (stubColor a) j/marginal (stubColor a) ≤ 1/1000 at hab'
  linarith

theorem exact_subcritical_exposure_row (plus : Bool) {n B : ℕ} (hn : B<n)
    (H : Match.History (stubColor (n := n)) (poolCounts plus n))
    (a : Stub n) (hB : H.locked.card ≤ B) (ha : a ∉ H.locked) (hi : excess (stubColor a) ≠ 0) :
    (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
         ((subcriticalRetention plus j:ℝ)*(excess j:ℝ))) ≤ (9:ℝ)/10 := by
  apply le_trans _ (subcritical_row_slack plus (stubColor a) hi)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (finite_class_upper plus hn H ha hB j)
    (mul_nonneg (subcriticalRetention plus j).2.1 (Nat.cast_nonneg _))

/-- At the two certified subcritical cuts, a live starting stub has a
geometrically small expected number of retained nonbacktracking path
continuations, in the exact finite prescribed-table ensemble. -/
theorem exact_subcritical_path_mass (plus : Bool) {n B : ℕ} (hn : B<n)
    (d : ℕ) (H : Match.History (stubColor (n := n)) (poolCounts plus n))
    (visited : Finset (Vertex n)) (a : Stub n)
    (hB : H.locked.card+2*d ≤ B) (ha : a ∉ H.locked) (hstart : owner a ∈ visited)
    (hvis : visitedCovers H visited) (hi : excess (stubColor a) ≠ 0) :
    H.expectation (fun q => pathMass q (fun j => subcriticalRetention plus j) d visited a) ≤ ((9:ℝ)/10)^d :=
  path_mass_subcritical (fun j => subcriticalRetention plus j) (fun j => (subcriticalRetention plus j).2.1)
    (fun j => (subcriticalRetention plus j).2.2) _ (by norm_num) B (exact_subcritical_exposure_row plus hn) d H visited a hB ha hstart hvis hi

#print axioms exact_subcritical_exposure_row
#print axioms exact_subcritical_path_mass

end Pairing
end
end Newman
