import NT.NetworkScience.DeletionOrdering.FiniteCuts
import NT.NetworkScience.DeletionOrdering.WeightedPhaseAverage
import NT.NetworkScience.DeletionOrdering.RetentionConcentration

open Set Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

open Match

def tableBlank {n : ℕ} {M : Counts} (p : Full (stubColor (n := n)) M) :
    History (stubColor (n := n)) M :=
  ⟨p,∅,by simp⟩

def tableBlankEquiv {n : ℕ} {M : Counts} (p : Full (stubColor (n := n)) M) :
    (tableBlank p).Completion ≃ Full (stubColor (n := n)) M where
  toFun := Subtype.val
  invFun p := ⟨p,by simp [tableBlank]⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev TableOutcome {n : ℕ} (M : Counts) := Full (stubColor (n := n)) M × (Vertex n→Bool)

def tableCutGraph {n : ℕ} (M : Counts) (o : TableOutcome (n := n) M) :
    SimpleGraph (Vertex n) := retainedGraph o.1 o.2

instance {n : ℕ} (M : Counts) (o : TableOutcome (n := n) M) :
    DecidableRel (tableCutGraph M o).Adj := fun _ _ => Classical.propDecidable _

def tableCutWeight {n : ℕ} (M : Counts) (s : Type3→Chance) (o : TableOutcome (n := n) M) : ℝ :=
  Retention.weight (fun v : Vertex n => (s v.1:ℝ)) ∅ o.2 /
    Fintype.card (Full (stubColor (n := n)) M)

lemma tableCutWeight_nonneg {n : ℕ} (M : Counts) (s : Type3→Chance) (o : TableOutcome (n := n) M) :
    0 ≤ tableCutWeight M s o :=
  div_nonneg (Retention.weight_nonneg _ _ _ (fun v => (s v.1).2.1)
    (fun v => (s v.1).2.2)) (Nat.cast_nonneg _)

def TableRowBound {n : ℕ} (M : Counts) (s : Type3→Chance) (B : ℕ) : Prop :=
  ∀ (H : History (stubColor (n := n)) M) (a : Stub n),
    H.locked.card ≤ B → a ∉ H.locked → excess (stubColor a) ≠ 0 →
    (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
      ((s j:ℝ)*(excess j:ℝ))) ≤ (9:ℝ)/10

lemma table_root_path_average {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M)
    (s : Type3→Chance) (d : ℕ) (hrow : TableRowBound (n := n) M s (2*(d+1)))
    (v : Vertex n) (a : Stub n) (ha : a ∈ owned v) :
    (tableBlank p).expectation (fun q =>
      pathMass q (fun j => (s j:ℝ)) (d+1) {v} a) ≤ 4*((9:ℝ)/10)^d := by
  let H := tableBlank p
  have hz : H.locked=∅ := rfl
  have howner := (Finset.mem_filter.mp ha).2
  have h := path_mass_comparison (fun j => (s j:ℝ)) (fun j => (s j).2.1)
    (fun j => (s j).2.2) ((9:ℝ)/10) (by norm_num)
    (2*(d+1)) hrow (d+1) H {v} a
    (by simp [hz]) (by simp [hz]) (by simp [howner]) (by simp [visitedCovers,hz])
  refine h.trans ?_
  by_cases hi : excess (stubColor a)=0
  · rw [if_pos hi,if_neg (Nat.succ_ne_zero d),Nat.add_sub_cancel]
  · rw [if_neg hi,pow_succ,mul_comm (((9:ℝ)/10)^d) ((9:ℝ)/10)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem table_expected_rootCount {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M)
    (s : Type3→Chance) (d : ℕ) (hrow : TableRowBound (n := n) M s (2*(d+1)))
    (v : Vertex n) :
    (∑ o : TableOutcome (n := n) M, tableCutWeight M s o * rootCount o.1 o.2 (d+1) v) ≤ 20*((9:ℝ)/10)^d := by
  let H := tableBlank p
  let f (p : Match.Full (stubColor (n := n)) M) :=
    (s v.1:ℝ) * ∑ a ∈ owned v, pathMass p (fun j => (s j:ℝ)) (d+1) {v} a
  have hm : (∑ o : TableOutcome (n := n) M, tableCutWeight M s o * rootCount o.1 o.2 (d+1) v) =
      H.expectation f := by
    rw [Fintype.sum_prod_type]
    unfold Match.History.expectation
    have he := Fintype.card_congr (tableBlankEquiv p)
    change Fintype.card H.Completion=Fintype.card (Match.Full (stubColor (n := n)) M) at he
    have hsum : (∑ q : H.Completion, f q.1) = ∑ q : Match.Full (stubColor (n := n)) M, f q :=
      (tableBlankEquiv p).sum_comp f
    rw [he,hsum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    change (∑ χ, (Retention.weight (fun w : Vertex n => (s w.1:ℝ)) ∅ χ /
      Fintype.card (Match.Full (stubColor (n := n)) M))*rootCount q χ (d+1) v) =
      f q/Fintype.card (Match.Full (stubColor (n := n)) M)
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [rootCount_expectation q (fun j => (s j:ℝ)) (d+1) v]
  rw [hm]
  unfold f
  rw [H.expectation_mul_const,H.expectation_sum]
  have ha' : (∑ a ∈ owned v, H.expectation (fun q => pathMass q (fun j => (s j:ℝ)) (d+1) {v} a)) ≤ ∑ _a ∈ owned v, 4*((9:ℝ)/10)^d :=
    Finset.sum_le_sum fun a ha => table_root_path_average p s d hrow v a ha
  have hm' := mul_le_mul_of_nonneg_left ha' (s v.1).2.1
  refine hm'.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,owned_card,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ := (s v.1).2.2
  have h₂ : (degree v.1:ℝ) ≤ 5 := Nat.cast_le.mpr (degree_bound _)
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  nlinarith only [h₃]

theorem table_expected_distant {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M)
    (s : Type3→Chance) (d : ℕ) (hrow : TableRowBound (n := n) M s (2*(d+1))) (hn : 0<n) :
    expectedDistant (tableCutGraph (n := n) M) (tableCutWeight (n := n) M s) (d+1) ≤ 20*((9:ℝ)/10)^d := by
  have hV : 0<(Fintype.card (Vertex n):ℝ) := by
    rw [vertex_card]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (by omega))
  unfold expectedDistant FiniteGraph.distantFraction
  simp only [card_as_indicator,← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_iff₀ hV).2
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ v : Vertex n, ∑ o : TableOutcome (n := n) M,
        tableCutWeight M s o * rootCount o.1 o.2 (d+1) v := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ (tableCutWeight_nonneg _ _ _)
      have hh := distant_indicator_le_rootCount o.1 o.2 (d+1) v
      split_ifs with h
      · have hh' : v ∈ FiniteGraph.distant (retainedGraph o.1 o.2) (d+1) := h
        rw [if_pos hh'] at hh
        exact hh
      · exact rootCount_nonneg _ _ _ _
    _ ≤ ∑ _v : Vertex n, 20*((9:ℝ)/10)^d :=
      Finset.sum_le_sum fun v _ => table_expected_rootCount p s d hrow v
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem conditional_subcritical_bound {n : ℕ} {M : Counts}
    (p : Full (stubColor (n := n)) M) (s : Type3→Chance) (d : ℕ)
    (hrow : TableRowBound (n := n) M s (2*(d+1))) (hn : 0<n) {ε : ℝ} (hε : 0<ε)
    (hcap : (FiniteGraph.ballCap 5 (d+1):ℝ) < ε*(Fintype.card (Vertex n):ℝ)) :
    linearProbability (tableCutGraph (n := n) M) (tableCutWeight M s) ε ≤ 20*((9:ℝ)/10)^d/ε := by
  letI : Nonempty (Vertex n) := Fintype.card_pos_iff.mp (by rw [vertex_card]; positivity)
  have hb := finite_ensemble_markov (tableCutGraph (n := n) M) (tableCutWeight M s)
    (tableCutWeight_nonneg M s) 5 (d+1) (fun o v => retained_degree_le_five o.1 o.2 v) ε hcap
  change ε*linearProbability (tableCutGraph (n := n) M) (tableCutWeight M s) ε ≤ expectedDistant (tableCutGraph (n := n) M) (tableCutWeight (n := n) M s) (d+1) at hb
  exact (le_div_iff₀ hε).2 (by rw [mul_comm]; exact hb.trans (table_expected_distant p s d hrow hn))

#print axioms conditional_subcritical_bound
end Pairing
end
end Newman
