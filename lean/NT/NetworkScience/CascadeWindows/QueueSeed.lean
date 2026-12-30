import NT.NetworkScience.CascadeWindows.QueuePools

open Finset Set MeasureTheory SimpleGraph Filter unitInterval
open scoped ENNReal unitInterval Topology MeasureTheory

namespace Watts.GraphQueue

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem zeroScan_positive {α : Type*} (edge fresh : α → Bool) (xs : List α) :
    ((cappedReveal edge fresh xs 0).seen.filter edge ≠ []) ↔ xs.filter edge ≠ [] := by
  induction xs with
  | nil => simp [cappedReveal]
  | cons x xs ih => cases he : edge x <;> simp [cappedReveal,he,ih]

theorem initial_nonempty_iff (G : SimpleGraph V) [DecidableRel G.Adj] (seed : V) :
    (initial G seed).queue.Nonempty ↔ ∃ u, G.Adj seed u := by
  classical
  change (((seedBase seed).hits G seed 0)).Nonempty ↔ _
  unfold hits
  rw [List.toFinset_nonempty_iff]
  unfold scan
  rw [zeroScan_positive]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨u,of_decide_eq_true (List.mem_filter.mp hu).2⟩
  · rintro ⟨u,ha⟩ h
    have hu : u ∈ ((seedBase seed).unqueried seed).sort (· ≤ ·) := by
      apply (mem_sort _).mpr
      exact ((seedBase seed).mem_unqueried seed u).mpr ⟨ha.symm.ne,by simp [seedBase]⟩
    have hm : u ∈ (((seedBase seed).unqueried seed).sort (· ≤ ·)).filter
        (fun w => decide (G.Adj seed w)) := List.mem_filter.mpr ⟨hu,decide_eq_true ha⟩
    rw [h] at hm
    exact List.not_mem_nil hm

theorem initial_queue_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (seed : V) :
    (initial G seed).queue.card ≤ 1 :=
  (seedBase seed).hits_card_le G seed 0

def seedEdges (seed : V) : Finset (Sym2 V) :=
  (univ.erase seed).map (incidentEmbedding seed)

theorem seedEdges_card (seed : V) : (seedEdges seed).card = Fintype.card V-1 := by
  simp [seedEdges]

theorem seedEdges_no_diag (seed : V) : ∀ e ∈ seedEdges seed, ¬e.IsDiag := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := mem_map.mp he
  simpa only [incidentEmbedding,Function.Embedding.coeFn_mk,Sym2.mk_isDiag_iff] using
    (mem_erase.mp hu).1.symm

/-- The marked input event that the seed scan exhausts the seed star
without finding an edge. -/
noncomputable def seedEmpty (seed : V) : Set (SimpleGraph V × (V → ℝ)) :=
  edgeCylinder ∅ (seedEdges seed) ×ˢ univ

theorem seedEmpty_measurable (seed : V) : MeasurableSet (seedEmpty seed) :=
  (edgeCylinder_measurable _ _).prod MeasurableSet.univ

theorem mem_seedEmpty (seed : V) (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → ℝ) :
    (G,φ) ∈ seedEmpty seed ↔ ¬(initial G seed).queue.Nonempty := by
  rw [initial_nonempty_iff]
  simp only [seedEmpty,Set.mem_prod,Set.mem_univ,and_true,edgeCylinder,coe_empty,
    Set.mem_setOf_eq,Set.empty_subset,true_and,Set.disjoint_left,not_exists]
  constructor
  · intro h u hu
    exact h (mem_map.mpr ⟨u,mem_erase.mpr ⟨hu.symm.ne,mem_univ _⟩,rfl⟩)
      ((G.mem_edgeSet).mpr hu)
  · intro h e he hadj
    obtain ⟨u,_,rfl⟩ := mem_map.mp he
    exact h u ((G.mem_edgeSet).mp hadj)

theorem seedEmpty_mass (p : I) (L : Law) (seed : V) :
    markedGraphMeasure V p L (seedEmpty seed) = (toNNReal (σ p) : ℝ≥0∞)^(Fintype.card V-1) := by
  rw [seedEmpty,markedGraphMeasure,Measure.prod_prod,measure_univ,mul_one,
    binomial_edge_cylinder p _ _ (by simp) (by simp) (seedEdges_no_diag seed),
    Finset.card_empty,pow_zero,one_mul,seedEdges_card]

/-- In the exact finite input experiment, the no-neighbor seed mass
converges to exp(-z). -/
theorem seedEmpty_limit {z : ℝ} (hz : 0 ≤ z) (L : Law)
    (seed : ∀ n : ℕ, Fin (n+1)) :
    Tendsto (fun n => (markedGraphMeasure (Fin (n+1)) (erParam z n) L
      (seedEmpty (seed n))).toReal) atTop (𝓝 (Real.exp (-z))) := by
  simp only [seedEmpty_mass,Fintype.card_fin,Nat.add_sub_cancel,ENNReal.toReal_pow,ENNReal.coe_toReal]
  have hmean : Tendsto (fun n : ℕ => (n:ℝ)*(-(z/((n:ℝ)+1)))) atTop (𝓝 (-z)) := by
    simpa [Nat.cast_add, mul_neg] using (shifted_mean_limit z 0).neg
  have h := Real.tendsto_one_add_pow_exp_of_tendsto hmean
  apply h.congr'
  obtain ⟨N,hN⟩ := exists_nat_gt z
  filter_upwards [eventually_ge_atTop N] with n hn
  have hzn : z ≤ (n:ℝ)+1 := by
    have h' : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hN,h']
  have he : (toNNReal (σ (erParam z n)) : ℝ) = 1-(erParam z n : ℝ) := rfl
  rw [he,erParam_value hz hzn]
  simp [sub_eq_add_neg,Nat.cast_add]

#print axioms initial_nonempty_iff
#print axioms seedEmpty_mass
#print axioms seedEmpty_limit

end Watts.GraphQueue
