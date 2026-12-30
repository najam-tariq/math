import NT.NetworkScience.DeletionOrdering.NearbySubcritical
import NT.NetworkScience.DeletionOrdering.WeightedTransfer

open Set Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

open Match

def conditionalGiantProbability (n : ℕ) (M : Counts) (s : Type3→Chance) (ε : ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Full (stubColor (n := n)) M =>
    Retention.average (fun v : Vertex n => (s v.1:ℝ)) ∅
      (fun χ => if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then 1 else 0))

lemma conditionalGiant_nonneg (n : ℕ) (M : Counts) (s : Type3→Chance) (ε : ℝ) :
    0 ≤ conditionalGiantProbability n M s ε := by
  unfold conditionalGiantProbability FiniteAverage.mean Retention.average
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro χ _
  apply mul_nonneg (Retention.weight_nonneg (fun v : Vertex n => (s v.1:ℝ)) ∅ χ
    (fun v => (s v.1).2.1) (fun v => (s v.1).2.2))
  change 0 ≤ (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (1:ℝ) else 0)
  split_ifs <;> norm_num

lemma conditionalGiant_le_one (n : ℕ) (M : Counts) (s : Type3→Chance) (ε : ℝ)
    [Nonempty (Full (stubColor (n := n)) M)] :
    conditionalGiantProbability n M s ε ≤ 1 := by
  unfold conditionalGiantProbability
  refine (FiniteAverage.mean_le _ (fun _ : Full (stubColor (n := n)) M => (1:ℝ)) ?_).trans_eq
    (FiniteAverage.mean_const 1)
  intro p
  refine (Retention.average_mono (fun v : Vertex n => (s v.1:ℝ)) ∅
    (fun v => (s v.1).2.1) (fun v => (s v.1).2.2) (g := fun _ => (1:ℝ)) ?_).trans_eq
    (Retention.average_const _ _ _)
  intro χ
  change (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (1:ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

lemma conditionalGiant_eq_linear (n : ℕ) (M : Counts) (s : Type3→Chance) (ε : ℝ) :
    conditionalGiantProbability n M s ε=
      linearProbability (tableCutGraph (n := n) M) (tableCutWeight M s) ε := by
  unfold conditionalGiantProbability linearProbability FiniteAverage.mean Retention.average
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ _
  change (Retention.weight (fun v : Vertex n => (s v.1:ℝ)) ∅ χ *
    (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (1:ℝ) else 0))/
    Fintype.card (Full (stubColor (n := n)) M) =
    (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then
      Retention.weight (fun v : Vertex n => (s v.1:ℝ)) ∅ χ / Fintype.card (Full (stubColor (n := n)) M)
      else 0)
  split_ifs <;> simp

/-- Both negative cuts remain subcritical in the weighted model.
This uses a uniform row bound on all tables within a fixed
neighborhood, not a comparison with only the exact reference table. -/
theorem weighted_subcritical_no_giant (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ =>
      weightedTableMean (stubColor (n := n+1)) (endpointTable plus)
        (fun M => conditionalGiantProbability (n+1) M (subcriticalRetention plus) ε)) atTop (𝓝 0) := by
  apply weighted_phase_transfer plus
  · intro n M _
    exact conditionalGiant_nonneg _ _ _ _
  · intro n M h
    letI := feasible_nonempty _ h
    exact conditionalGiant_le_one _ _ _ _
  · intro b hb
    have hlim : Tendsto (fun d : ℕ => 20*((9:ℝ)/10)^d) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9:ℝ)/10)
          (by norm_num : (9:ℝ)/10<1)).const_mul 20)
    obtain ⟨d,hd⟩ := ((tendsto_order.1 hlim).2 _ (mul_pos hb hε)).exists
    let N := max (2*(d+1)+1) (⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1)
    refine ⟨1/50000,by norm_num,N,?_⟩
    intro n hn M hM hnear
    let p := Classical.choice (feasible_nonempty _ hM)
    have hsz : 2*(d+1)<n+1 := by
      have he := (le_max_left (2*(d+1)+1) (⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1)).trans hn
      omega
    have hc : (FiniteGraph.ballCap 5 (d+1):ℝ)<ε*(Fintype.card (Vertex (n+1)):ℝ) := by
      rw [vertex_card]
      have hn' : ⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1 ≤ n :=
        (le_max_right _ _).trans hn
      have hh : ((⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊:ℕ):ℝ)<(n:ℝ) :=
        Nat.cast_lt.mpr hn'
      have hi := (Nat.le_ceil ((FiniteGraph.ballCap 5 (d+1):ℝ)/ε)).trans_lt hh
      have hj := (div_lt_iff₀ hε).mp hi
      have hk : (n:ℝ) ≤ ((178000*(n+1):ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hj.trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hk hε.le)
    rw [conditionalGiant_eq_linear]
    exact (conditional_subcritical_bound p _ d (nearby_subcritical_row plus hsz hnear.le)
      (Nat.succ_pos n) hε hc).trans (by
        apply (div_le_iff₀ hε).2
        exact hd.le)

#print axioms weighted_subcritical_no_giant

end Pairing
end
end Newman
