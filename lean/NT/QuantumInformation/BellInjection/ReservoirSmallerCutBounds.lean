import NT.QuantumInformation.BellInjection.EntropyPartialTrace
import NT.QuantumInformation.BellInjection.ReservoirGridSelection

open Finset Matrix
open scoped Classical BigOperators ComplexOrder Matrix
namespace FastScramblers

theorem initial_largestCut_extension {n : ℕ} (S : Finset (Fin (n+1))) (hS : S.card≤n/2) :
    ∃ T : ScramblingInitialLargestCut n,S⊆T.1 := by
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
    (show n/2≤(Finset.univ : Finset (Fin (n+1))).card by simp only [Finset.card_univ,Fintype.card_fin]; omega)
  exact ⟨⟨T,hT⟩,hST⟩

theorem final_largestCut_extension {n : ℕ} (S : Finset (ScramblingSites n)) (hS : S.card≤n/2) :
    ∃ T : ScramblingLargestCut n,S⊆T.1 := by
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
    (show n/2≤(Finset.univ : Finset (ScramblingSites n)).card by
      simp only [ScramblingSites,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]; omega)
  exact ⟨⟨T,hT⟩,hST⟩

variable {A B R : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype R] [DecidableEq R]

/-- The dual trace distance contracts on discarding a tensor factor. -/
theorem dualTraceNorm_partialTrace_sub_le (P Q : Matrix (A×B) (A×B) ℂ) :
    dualTraceNorm (traceOutRight P-traceOutRight Q)≤dualTraceNorm (P-Q) := by
  rw [← traceOutRight_sub]
  apply (dualTraceNorm_le_iff _ _).mpr
  exact ((dualTraceNorm_le_iff _ _).mp le_rfl).traceOutRight

omit [Nonempty A] in
lemma traceOutRight_withUniform (P : Matrix A A ℂ) : traceOutRight (withUniform B P)=P := by
  ext a b
  simp only [traceOutRight,withUniform_apply,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hb : (Fintype.card B:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Discarding a tensor factor preserves the same distance budget
to the ideal retained cut with its reference, and does not increase
the physical entropy deficit. -/
theorem smallerCut_inherits_bounds [Nonempty R]
    (P : Matrix (A×B) (A×B) ℂ) (hP : P.PosSemidef) (ht : P.trace=1)
    (Z : Matrix ((R×A)×B) ((R×A)×B) ℂ) (σ : Matrix R R ℂ) {ε η : ℝ}
    (htrace : dualTraceNorm (Z-withUniform B (withUniform A σ))≤ε)
    (hentropy : Real.log (Fintype.card (A×B):ℝ)-vonNeumannEntropy P≤η) :
    dualTraceNorm (traceOutRight Z-withUniform A σ)≤ε ∧
      Real.log (Fintype.card A:ℝ)-vonNeumannEntropy (traceOutRight P)≤η := by
  refine ⟨?_,(vonNeumannEntropy_deficit_traceOutRight_le hP ht).trans hentropy⟩
  have h := dualTraceNorm_partialTrace_sub_le Z (withUniform B (withUniform A σ))
  rw [traceOutRight_withUniform] at h
  exact h.trans htrace

#print axioms initial_largestCut_extension
#print axioms final_largestCut_extension
#print axioms smallerCut_inherits_bounds

end FastScramblers
