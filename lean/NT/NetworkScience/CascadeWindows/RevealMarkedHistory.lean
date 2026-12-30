import NT.NetworkScience.CascadeWindows.ThresholdBlocks

open Finset Set SimpleGraph MeasureTheory unitInterval
open scoped ENNReal NNReal unitInterval BigOperators

namespace Watts

/-- A reveal history records exact outcomes of tested edges and one
set of permitted threshold values for each tested vertex. -/
def markedHistory {V : Type*} (A D : Finset (Sym2 V)) (U : Finset V)
    (T : V → Set ℝ) : Set (SimpleGraph V × (V → ℝ)) :=
  edgeCylinder A D ×ˢ (↑U : Set V).pi T

/-- Query any disjoint family of untested edge blocks and a new
vertex's mark after a rectangular history. Edge blocks and the mark
retain their original laws. This is an equality of joint masses and
also applies to histories of probability zero. -/
theorem marked_history_fresh_counts_and_mark {V J : Type*} [Fintype V]
    (p : I) (L : Law) (A D : Finset (Sym2 V)) (U : Finset V) (T : V → Set ℝ)
    (v : V) (hv : v ∉ U) (W : Set ℝ)
    (B : Finset J) (C : J → Finset (Sym2 V)) (b : J → ℕ)
    (hAD : Disjoint A D)
    (hA : ∀ e ∈ A, ¬e.IsDiag) (hD : ∀ e ∈ D, ¬e.IsDiag)
    (hAC : ∀ i ∈ B, Disjoint A (C i)) (hDC : ∀ i ∈ B, Disjoint D (C i))
    (hCC : (↑B : Set J).PairwiseDisjoint C)
    (hC : ∀ i ∈ B, ∀ e ∈ C i, ¬e.IsDiag) :
    markedGraphMeasure V p L
        (edgeAndCounts A D B C b ×ˢ ((↑U : Set V).pi T ∩ {φ | φ v ∈ W})) =
      markedGraphMeasure V p L (markedHistory A D U T) *
        ((∏ i ∈ B, testedMass p (C i).card (b i)) * thresholdMeasure L W) := by
  classical
  have hPi : (↑U : Set V).pi T ∩ {φ | φ v ∈ W} =
      (↑(insert v U) : Set V).pi (Function.update T v W) := by
    ext φ
    change ((∀ x ∈ U, φ x ∈ T x) ∧ φ v ∈ W) ↔
      ∀ x ∈ insert v U, φ x ∈ Function.update T v W x
    rw [Finset.forall_mem_insert]
    simp only [Function.update_self]
    have ht : (∀ x ∈ U, φ x ∈ Function.update T v W x) ↔ (∀ x ∈ U, φ x ∈ T x) := by
      apply forall₂_congr
      intro x hx
      have hxv : x ≠ v := fun he => hv (he ▸ hx)
      rw [Function.update_of_ne hxv]
    rw [ht, and_comm]
  rw [markedHistory,markedGraphMeasure, Measure.prod_prod,Measure.prod_prod,hPi,
    binomial_edge_block_counts p A D B C b hAD hA hD hAC hDC hCC hC,
    binomial_edge_cylinder p A D hAD hA hD,Measure.pi_pi_finset,Measure.pi_pi_finset,
    prod_insert hv,Function.update_self]
  have ht : ∏ x ∈ U, thresholdMeasure L (Function.update T v W x) =
      ∏ x ∈ U, thresholdMeasure L (T x) := by
    apply prod_congr rfl
    intro x hx
    rw [Function.update_of_ne (fun he => hv (he ▸ hx) : x ≠ v)]
  rw [ht]
  ac_rfl

/-- The exact successful row for a test with one known parent. The
tested vertex has `k` positive edges into the fresh pool and no
positive edges into either excluded pool, so its mark is tested
against degree `k+1`. The caller provides the disjoint edge blocks. -/
theorem marked_history_vulnerable_row {V J : Type*} [Fintype V]
    (p : I) (L : Law) (A D : Finset (Sym2 V)) (U : Finset V) (T : V → Set ℝ)
    (v : V) (hv : v ∉ U) (B : Finset J) (C : J → Finset (Sym2 V)) (b : J → ℕ)
    (k : ℕ)
    (hAD : Disjoint A D)
    (hA : ∀ e ∈ A, ¬e.IsDiag) (hD : ∀ e ∈ D, ¬e.IsDiag)
    (hAC : ∀ i ∈ B, Disjoint A (C i)) (hDC : ∀ i ∈ B, Disjoint D (C i))
    (hCC : (↑B : Set J).PairwiseDisjoint C)
    (hC : ∀ i ∈ B, ∀ e ∈ C i, ¬e.IsDiag) :
    markedGraphMeasure V p L
        (edgeAndCounts A D B C b ×ˢ ((↑U : Set V).pi T ∩ {φ | φ v ≤ cut (k+1)})) =
      markedGraphMeasure V p L (markedHistory A D U T) *
        ((∏ i ∈ B, testedMass p (C i).card (b i)) * ENNReal.ofReal (vulnerability L (k+1))) := by
  have h := marked_history_fresh_counts_and_mark p L A D U T v hv (Iic (cut (k+1)))
    B C b hAD hA hD hAC hDC hCC hC
  simpa only [thresholdMeasure_vulnerability L (Nat.succ_pos k)] using h

#print axioms marked_history_fresh_counts_and_mark
#print axioms marked_history_vulnerable_row

end Watts
