import NT.NetworkScience.CascadeWindows.EdgeBlocks
import NT.NetworkScience.CascadeWindows.MarkedGraphLaw

open Set Finset SimpleGraph MeasureTheory
open scoped ENNReal NNReal unitInterval BigOperators

namespace Watts

open unitInterval

/-- Simultaneous threshold tests on distinct embedded vertices. -/
def markChecks {J V : Type*} (v : J ↪ V) (d : J → ℕ) : Set (V → ℝ) :=
  {φ | ∀ i, φ (v i) ≤ cut (d i)}

theorem threshold_pi_markChecks {V J : Type*} [Fintype V] [Fintype J]
    (L : Law) (v : J ↪ V) (d : J → ℕ) (hd : ∀ i, 0 < d i) :
    (Measure.pi (fun _ : V => thresholdMeasure L)) (markChecks v d) =
      ∏ i, ENNReal.ofReal (vulnerability L (d i)) := by
  classical
  let sample : Finset V := Finset.univ.map v
  let deg : V → ℕ := fun a => if h : ∃ i, v i=a then d (Classical.choose h) else 1
  have hdeg (i : J) : deg (v i) = d i := by
    unfold deg
    rw [dif_pos (show ∃ j, v j=v i from ⟨i,rfl⟩)]
    exact congrArg d (v.injective (Classical.choose_spec (show ∃ j, v j=v i from ⟨i,rfl⟩)))
  have he : markChecks v d = (↑sample : Set V).pi (fun a => Iic (cut (deg a))) := by
    ext φ
    change (∀ i, φ (v i) ≤ cut (d i)) ↔ ∀ a∈(↑sample : Set V), φ a ≤ cut (deg a)
    constructor
    · rintro h _ ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      rw [hdeg]
      exact h i
    · intro h i
      have hi := h (v i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩)
      rwa [hdeg] at hi
  rw [he,Measure.pi_pi_finset]
  dsimp [sample]
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  rw [hdeg,thresholdMeasure_vulnerability L (hd i)]

/-- A necessary test for vulnerable vertices on a fixed path:
count only independent exterior edge blocks and the specified
mandatory degree at each tested vertex. Dropping the remaining
edges makes each threshold comparison weaker. -/
def externalScreen {V J : Type*} (A : Finset (Sym2 V))
    (C : J → Finset (Sym2 V)) (v : J ↪ V) (d : J → ℕ) :
    Set (SimpleGraph V × (V → ℝ)) :=
  {ω | (↑A : Set (Sym2 V)) ⊆ ω.1.edgeSet ∧
    ∀ i, ω.2 (v i) ≤ cut (d i+(presentAmong ω.1 (C i)).card)}

noncomputable def markedTestSum (p : I) (L : Law) (d m : ℕ) : ℝ≥0∞ :=
  ∑ k : Fin (m+1), testedMass p m k.val * ENNReal.ofReal (vulnerability L (d+k.val))

/-- The exact finite binomial laws on disjoint exterior blocks
give an upper bound for a simultaneous degree-dependent
threshold test, jointly with forced path edges. -/
theorem bound_external_screen {V J : Type*} [Fintype V] [Fintype J]
    (p : I) (L : Law) (A : Finset (Sym2 V))
    (C : J → Finset (Sym2 V)) (v : J ↪ V) (d : J → ℕ)
    (hA : ∀ e∈A, ¬e.IsDiag) (hC : ∀ i, ∀ e∈C i, ¬e.IsDiag)
    (hAC : ∀ i, Disjoint A (C i)) (hCC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hd : ∀ i, 0 < d i) :
    markedGraphMeasure V p L (externalScreen A C v d) ≤
      (toNNReal p : ℝ≥0∞)^A.card * ∏ i, markedTestSum p L (d i) (C i).card := by
  classical
  let E := fun b : (∀ i, Fin ((C i).card+1)) =>
    edgeAndCounts A ∅ Finset.univ C (fun i => (b i).val) ×ˢ
      markChecks v (fun i => d i+(b i).val)
  have hsub : externalScreen A C v d ⊆ ⋃ b, E b := by
    intro ω hω
    let b (i : J) : Fin ((C i).card+1) :=
      ⟨(presentAmong ω.1 (C i)).card, Nat.lt_succ_iff.mpr
        (Finset.card_le_card (fun e he => ((presentAmong_spec _ _ _).mp he).1))⟩
    apply mem_iUnion.mpr
    refine ⟨b,?_⟩
    exact ⟨⟨⟨hω.1,by simp⟩,fun _ _ => rfl⟩,hω.2⟩
  refine ((measure_mono hsub).trans (measure_iUnion_le E)).trans_eq ?_
  rw [tsum_fintype]
  have hrow (b : ∀ i, Fin ((C i).card+1)) :
      markedGraphMeasure V p L (E b) =
        (toNNReal p : ℝ≥0∞)^A.card *
          ∏ i, testedMass p (C i).card (b i).val *
            ENNReal.ofReal (vulnerability L (d i+(b i).val)) := by
    unfold E markedGraphMeasure
    rw [Measure.prod_prod,
      binomial_edge_block_counts p A ∅ Finset.univ C (fun i => (b i).val)
        (by simp) hA (by simp) (fun i _ => hAC i) (by simp)
        (fun _ _ _ _ h => hCC h) (fun i _ => hC i),
      threshold_pi_markChecks L v _ (fun i => (hd i).trans_le (Nat.le_add_right _ _))]
    simp only [Finset.card_empty,pow_zero,mul_one,mul_assoc,Finset.prod_mul_distrib]
  simp_rw [hrow]
  rw [← Finset.mul_sum]
  unfold markedTestSum
  rw [Fintype.prod_sum]

#print axioms bound_external_screen

end Watts
