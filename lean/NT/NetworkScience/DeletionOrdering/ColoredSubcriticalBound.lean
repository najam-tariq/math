import NT.NetworkScience.DeletionOrdering.ColoredRetainedTrace
import NT.NetworkScience.DeletionOrdering.FiniteCuts
import NT.NetworkScience.DeletionOrdering.RetentionConcentration

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace ColoredTrace

open Match

variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V] (L : Layout A V)

def tableBlank {M : Pairing.Counts} (p : Full L.stubColor M) :
    History L.stubColor M :=
  ⟨p,∅,by simp⟩

def tableBlankEquiv {M : Pairing.Counts} (p : Full L.stubColor M) :
    (tableBlank L p).Completion ≃ Full L.stubColor M where
  toFun := Subtype.val
  invFun p := ⟨p,by simp [tableBlank]⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev TableOutcome (M : Pairing.Counts) := Full L.stubColor M × (V→Bool)

def tableCutGraph (M : Pairing.Counts) (o : TableOutcome L M) :
    SimpleGraph V := retainedGraph L o.1 o.2

instance (M : Pairing.Counts) (o : TableOutcome L M) :
    DecidableRel (tableCutGraph L M o).Adj := fun _ _ => Classical.propDecidable _

def tableCutWeight (M : Pairing.Counts) (s : Type3 → Chance) (o : TableOutcome L M) : ℝ :=
  Retention.weight (fun v : V => (s (L.vertexType v):ℝ)) ∅ o.2 /
    Fintype.card (Full L.stubColor M)

lemma tableCutWeight_nonneg (M : Pairing.Counts) (s : Type3 → Chance) (o : TableOutcome L M) :
    0 ≤ tableCutWeight L M s o :=
  div_nonneg (Retention.weight_nonneg _ _ _ (fun v => (s (L.vertexType v)).2.1)
    (fun v => (s (L.vertexType v)).2.2)) (Nat.cast_nonneg _)

def TableRowBound (M : Pairing.Counts) (s : Type3 → Chance) (B : ℕ) : Prop :=
  ∀ (H : History L.stubColor M) (a : A),
    H.locked.card ≤ B → a ∉ H.locked → excess (L.stubColor a) ≠ 0 →
    (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
      ((s j:ℝ)*(excess j:ℝ))) ≤ (9:ℝ)/10

lemma table_root_path_average {M : Pairing.Counts} (p : Match.Full L.stubColor M)
    (s : Type3 → Chance) (d : ℕ) (hrow : TableRowBound L M s (2*(d+1)))
    (v : V) (a : A) (ha : a ∈ L.owned v) :
    (tableBlank L p).expectation (fun q =>
      pathMass L q (fun j => (s j:ℝ)) (d+1) {v} a) ≤ 4*((9:ℝ)/10)^d := by
  let H := tableBlank L p
  have hz : H.locked=∅ := rfl
  have howner := (mem_owned L _ _).mp ha
  have h := path_mass_comparison L (fun j => (s j:ℝ)) (fun j => (s j).2.1)
    (fun j => (s j).2.2) ((9:ℝ)/10) (by norm_num)
    (2*(d+1)) hrow (d+1) H {v} a
    (by simp [hz]) (by simp [hz]) (by simp [howner]) (by simp [visitedCovers,hz])
  refine h.trans ?_
  by_cases hi : excess (L.stubColor a)=0
  · rw [if_pos hi,if_neg (Nat.succ_ne_zero d),Nat.add_sub_cancel]
  · rw [if_neg hi,pow_succ,mul_comm (((9:ℝ)/10)^d) ((9:ℝ)/10)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem table_expected_rootCount {M : Pairing.Counts} (p : Match.Full L.stubColor M)
    (s : Type3 → Chance) (d : ℕ) (hrow : TableRowBound L M s (2*(d+1)))
    (v : V) :
    (∑ o : TableOutcome L M, tableCutWeight L M s o * rootCount L o.1 o.2 (d+1) v) ≤ 20*((9:ℝ)/10)^d := by
  let H := tableBlank L p
  let f (p : Match.Full L.stubColor M) :=
    (s (L.vertexType v):ℝ) * ∑ a ∈ L.owned v, pathMass L p (fun j => (s j:ℝ)) (d+1) {v} a
  have hm : (∑ o : TableOutcome L M, tableCutWeight L M s o * rootCount L o.1 o.2 (d+1) v) =
      H.expectation f := by
    rw [Fintype.sum_prod_type]
    unfold Match.History.expectation
    have he := Fintype.card_congr (tableBlankEquiv L p)
    change Fintype.card H.Completion=Fintype.card (Match.Full L.stubColor M) at he
    have hsum : (∑ q : H.Completion, f q.1) = ∑ q : Match.Full L.stubColor M, f q :=
      (tableBlankEquiv L p).sum_comp f
    rw [he,hsum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    change (∑ χ, (Retention.weight (fun w : V => (s (L.vertexType w):ℝ)) ∅ χ /
      Fintype.card (Match.Full L.stubColor M))*rootCount L q χ (d+1) v) =
      f q/Fintype.card (Match.Full L.stubColor M)
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [rootCount_expectation L q (fun j => (s j:ℝ)) (d+1) v]
  rw [hm]
  unfold f
  rw [H.expectation_mul_const,H.expectation_sum]
  have ha' : (∑ a ∈ L.owned v, H.expectation (fun q => pathMass L q (fun j => (s j:ℝ)) (d+1) {v} a)) ≤ ∑ _a ∈ L.owned v, 4*((9:ℝ)/10)^d :=
    Finset.sum_le_sum fun a ha => table_root_path_average L p s d hrow v a ha
  have hm' := mul_le_mul_of_nonneg_left ha' (s (L.vertexType v)).2.1
  refine hm'.trans ?_
  have he : (L.owned v).card=degree (L.vertexType v) := L.card_owned v
  rw [Finset.sum_const,nsmul_eq_mul,he,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ := (s (L.vertexType v)).2.2
  have h₂ : (degree (L.vertexType v):ℝ) ≤ 5 := Nat.cast_le.mpr (Pairing.degree_bound _)
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  nlinarith only [h₃]

theorem table_expected_distant {M : Pairing.Counts} (p : Match.Full L.stubColor M)
    (s : Type3 → Chance) (d : ℕ) (hrow : TableRowBound L M s (2*(d+1))) (hn : 0<Fintype.card V) :
    expectedDistant (tableCutGraph L M) (tableCutWeight L M s) (d+1) ≤ 20*((9:ℝ)/10)^d := by
  have hV : 0<(Fintype.card V:ℝ) := by
    exact Nat.cast_pos.mpr hn
  unfold expectedDistant FiniteGraph.distantFraction
  simp only [Pairing.card_as_indicator,← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_iff₀ hV).2
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ v : V, ∑ o : TableOutcome L M,
        tableCutWeight L M s o * rootCount L o.1 o.2 (d+1) v := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ (tableCutWeight_nonneg L _ _ _)
      have hh := distant_indicator_le_rootCount L o.1 o.2 (d+1) v
      split_ifs with h
      · have hh' : v ∈ FiniteGraph.distant (retainedGraph L o.1 o.2) (d+1) := h
        rw [if_pos hh'] at hh
        exact hh
      · exact rootCount_nonneg L _ _ _ _
    _ ≤ ∑ _v : V, 20*((9:ℝ)/10)^d :=
      Finset.sum_le_sum fun v _ => table_expected_rootCount L p s d hrow v
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem conditional_subcritical_bound {M : Pairing.Counts}
    (p : Full L.stubColor M) (s : Type3 → Chance) (d : ℕ)
    (hrow : TableRowBound L M s (2*(d+1))) (hn : 0<Fintype.card V) {ε : ℝ} (hε : 0<ε)
    (hcap : (FiniteGraph.ballCap 5 (d+1):ℝ) < ε*(Fintype.card V:ℝ)) :
    linearProbability (tableCutGraph L M) (tableCutWeight L M s) ε ≤ 20*((9:ℝ)/10)^d/ε := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (hn)
  have hb := finite_ensemble_markov (tableCutGraph L M) (tableCutWeight L M s)
    (tableCutWeight_nonneg L M s) 5 (d+1) (fun o v => retained_degree_le_five L o.1 o.2 v) ε hcap
  change ε*linearProbability (tableCutGraph L M) (tableCutWeight L M s) ε ≤ expectedDistant (tableCutGraph L M) (tableCutWeight L M s) (d+1) at hb
  exact (le_div_iff₀ hε).2 (by rw [mul_comm]; exact hb.trans (table_expected_distant L p s d hrow hn))

#print axioms conditional_subcritical_bound

end ColoredTrace
end
end Newman
