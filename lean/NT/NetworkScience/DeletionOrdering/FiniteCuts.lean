import NT.NetworkScience.DeletionOrdering.RetainedPath
import NT.NetworkScience.DeletionOrdering.PathCuts

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section

namespace Pairing

def blank (plus : Bool) (n : ℕ) : Match.History (stubColor (n := n)) (poolCounts plus n) where
  reference := exactFull plus n
  locked := ∅
  closed _ h := by simp at h

def blankEquiv (plus : Bool) (n : ℕ) :
    (blank plus n).Completion ≃ Match.Full (stubColor (n := n)) (poolCounts plus n) where
  toFun := Subtype.val
  invFun p := ⟨p,by simp [blank]⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev CutOutcome (plus : Bool) (n : ℕ) := (blank plus n).Completion × (Vertex n→Bool)

def cutGraph (plus : Bool) (n : ℕ) (o : CutOutcome plus n) : SimpleGraph (Vertex n) :=
  retainedGraph o.1.1 o.2

instance (plus : Bool) (n : ℕ) (o : CutOutcome plus n) :
    DecidableRel (cutGraph plus n o).Adj := fun _ _ => Classical.propDecidable _

def cutWeight (plus : Bool) (n : ℕ) (o : CutOutcome plus n) : ℝ :=
  Retention.weight (fun v : Vertex n => (subcriticalRetention plus v.1:ℝ)) ∅ o.2 /
    Fintype.card (blank plus n).Completion

lemma cutWeight_nonneg (plus : Bool) (n : ℕ) (o : CutOutcome plus n) : 0 ≤ cutWeight plus n o :=
  div_nonneg (Retention.weight_nonneg _ _ _ (fun v => (subcriticalRetention plus v.1).2.1)
    (fun v => (subcriticalRetention plus v.1).2.2)) (Nat.cast_nonneg _)

lemma cutWeight_sum (plus : Bool) (n : ℕ) : ∑ o : CutOutcome plus n, cutWeight plus n o = 1 := by
  rw [Fintype.sum_prod_type]
  unfold cutWeight
  simp_rw [← Finset.sum_div,Retention.weight_sum]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,div_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma vertex_card (n : ℕ) : Fintype.card (Vertex n) = 178000*n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  norm_num [Fin.sum_univ_three,vertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

lemma root_path_average (plus : Bool) {n : ℕ} (d : ℕ) (hn : 2*(d+1)<n)
    (v : Vertex n) (a : Stub n) (ha : a∈owned v) :
    (blank plus n).expectation (fun q =>
      pathMass q (fun j => (subcriticalRetention plus j:ℝ)) (d+1) {v} a) ≤ 4*((9:ℝ)/10)^d := by
  let H := blank plus n
  let s (j : Type3) := (subcriticalRetention plus j:ℝ)
  have hz : H.locked=∅ := rfl
  have howner := (Finset.mem_filter.mp ha).2
  have h := path_mass_comparison s (fun j => (subcriticalRetention plus j).2.1)
    (fun j => (subcriticalRetention plus j).2.2) ((9:ℝ)/10) (by norm_num)
    (2*(d+1)) (exact_subcritical_exposure_row plus hn) (d+1) H {v} a
    (by simp [hz]) (by simp [hz]) (by simp [howner]) (by simp [visitedCovers,hz])
  refine h.trans ?_
  by_cases hi : excess (stubColor a)=0
  · rw [if_pos hi,if_neg (Nat.succ_ne_zero d),Nat.add_sub_cancel]
  · rw [if_neg hi,pow_succ,mul_comm (((9:ℝ)/10)^d) ((9:ℝ)/10)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem expected_rootCount_bound (plus : Bool) {n : ℕ} (d : ℕ) (hn : 2*(d+1)<n)
    (v : Vertex n) :
    (∑ o : CutOutcome plus n, cutWeight plus n o * rootCount o.1.1 o.2 (d+1) v) ≤
      20*((9:ℝ)/10)^d := by
  let H := blank plus n
  let s (j : Type3) := (subcriticalRetention plus j:ℝ)
  let f (p : Match.Full (stubColor (n := n)) (poolCounts plus n)) :=
    s v.1 * ∑ a∈owned v, pathMass p s (d+1) {v} a
  have hm : (∑ o : CutOutcome plus n, cutWeight plus n o * rootCount o.1.1 o.2 (d+1) v) =
      H.expectation f := by
    rw [Fintype.sum_prod_type]
    unfold Match.History.expectation
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ χ, (Retention.weight (fun w : Vertex n => s w.1) ∅ χ /
      Fintype.card H.Completion)*rootCount p.1 χ (d+1) v) = f p.1/Fintype.card H.Completion
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [rootCount_expectation]
  rw [hm]
  unfold f
  rw [H.expectation_mul_const,H.expectation_sum]
  have ha' : (∑ a∈owned v, H.expectation (fun q => pathMass q s (d+1) {v} a)) ≤
      ∑ _a∈owned v, 4*((9:ℝ)/10)^d :=
    Finset.sum_le_sum fun a ha => root_path_average plus d hn v a ha
  have hm' := mul_le_mul_of_nonneg_left ha' (subcriticalRetention plus v.1).2.1
  refine hm'.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,owned_card,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ := (subcriticalRetention plus v.1).2.2
  have h₂ : (degree v.1:ℝ)≤5 := Nat.cast_le.mpr (degree_bound _)
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num : (0:ℝ)≤1)
  nlinarith only [h₃]

lemma card_as_indicator {V : Type*} [Fintype V] (T : Finset V) :
    (T.card:ℝ) = ∑ v : V, if v∈T then 1 else 0 := by
  have he : (Finset.univ.filter fun v => v∈T)=T := by ext v; simp
  symm
  simpa only [he] using (Finset.sum_boole (R := ℝ) (fun v => v∈T) Finset.univ)

theorem expected_distant_bound (plus : Bool) {n : ℕ} (d : ℕ) (hn : 2*(d+1)<n) :
    expectedDistant (cutGraph plus n) (cutWeight plus n) (d+1) ≤ 20*((9:ℝ)/10)^d := by
  have hV : 0<(Fintype.card (Vertex n):ℝ) := by
    rw [vertex_card]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (by omega))
  unfold expectedDistant FiniteGraph.distantFraction
  simp only [card_as_indicator,← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_iff₀ hV).2
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ v : Vertex n, ∑ o : CutOutcome plus n,
        cutWeight plus n o * rootCount o.1.1 o.2 (d+1) v := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ (cutWeight_nonneg _ _ _)
      have hh := distant_indicator_le_rootCount o.1.1 o.2 (d+1) v
      split_ifs with h
      · have hh' : v∈FiniteGraph.distant (retainedGraph o.1.1 o.2) (d+1) := h
        rw [if_pos hh'] at hh
        exact hh
      · exact rootCount_nonneg _ _ _ _
    _ ≤ ∑ _v : Vertex n, 20*((9:ℝ)/10)^d :=
      Finset.sum_le_sum fun v _ => expected_rootCount_bound plus d hn v
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

/-- For each of the two explicit subcritical cuts, in the uniform exact
finite mixing-table ensemble with independent site retention, the
probability of a component occupying a fixed positive fraction of all
original vertices tends to zero. -/
theorem exact_subcritical_no_giant (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => linearProbability (cutGraph plus (n+1)) (cutWeight plus (n+1)) ε)
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    exact Eventually.of_forall fun n => ht.trans_le (by
      unfold linearProbability
      exact Finset.sum_nonneg fun o _ => by split_ifs <;> simp [cutWeight_nonneg])
  · intro t ht
    have hlim : Tendsto (fun d : ℕ => 20*((9:ℝ)/10)^d) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(9:ℝ)/10) (by norm_num : (9:ℝ)/10<1)).const_mul 20)
    obtain ⟨d,hd⟩ := ((tendsto_order.1 hlim).2 _ (mul_pos hε ht)).exists
    have hV : Tendsto (fun n : ℕ => (Fintype.card (Vertex (n+1)):ℝ)) atTop atTop := by
      simp only [vertex_card,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    have hc : ∀ᶠ n in atTop, (FiniteGraph.ballCap 5 (d+1):ℝ) < ε*(Fintype.card (Vertex (n+1)):ℝ) :=
      (hV.const_mul_atTop hε).eventually (eventually_gt_atTop _)
    filter_upwards [eventually_gt_atTop (2*(d+1)),hc] with n hn hcap
    haveI : Nonempty (Vertex (n+1)) := Fintype.card_pos_iff.mp (by rw [vertex_card]; omega)
    have hb := finite_ensemble_markov (cutGraph plus (n+1)) (cutWeight plus (n+1))
      (cutWeight_nonneg plus (n+1)) 5 (d+1) (fun o v => retained_degree_le_five _ _ v) ε hcap
    change ε * linearProbability (cutGraph plus (n+1)) (cutWeight plus (n+1)) ε ≤
      expectedDistant (cutGraph plus (n+1)) (cutWeight plus (n+1)) (d+1) at hb
    exact lt_of_mul_lt_mul_left (hb.trans_lt ((expected_distant_bound plus d (by omega)).trans_lt hd)) hε.le

#print axioms exact_subcritical_no_giant

end Pairing
end
end Newman
