import NT.NetworkScience.NetworkStability.Comparison
import NT.NetworkScience.NetworkStability.Matching

namespace May

open Filter Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

theorem gaussian_coordinates_nonzero {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : v≠0) :
    ∀ᵐ x : WeightSample ι ∂gaussianWeights v, ∀ e : ι×ι, x e≠0 := by
  classical
  rw [ae_all_iff]
  intro e
  rw [ae_iff]
  haveI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv
  have h₀ : (gaussianReal 0 v) {0}=0 := measure_singleton 0
  have h := Measure.pi_eval_preimage_null (fun _ : ι×ι=>gaussianReal 0 v) (i:=e) h₀
  simpa only [gaussianWeights,not_not] using h

theorem realized_mask {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Links ι} (hS : S⊆directed ι)
    {v : ℝ≥0} (hv : v≠0) :
    ∀ᵐ x : WeightSample ι ∂gaussianWeights v,
      ∀ i j, weighted S x i j≠0 ↔ (i,j)∈S := by
  filter_upwards [gaussian_coordinates_nonzero (ι:=ι) hv] with x hx
  intro i j
  by_cases h : (i,j)∈S
  · have hn : i≠j := (mem_directed _).mp (hS h)
    simp [weighted,hn,h,hx (i,j)]
  · simp [weighted,h]

theorem blockMask_directed (K d : ℕ) (c : Bool) :
    blockMask K d c⊆directed (Species K d) := by
  intro e he
  obtain ⟨a,b⟩ := e
  apply (mem_directed _).mpr
  intro h
  change a=b at h
  subst b
  rcases (mem_blockMask _ _ _).mp he with h|h
  · exact h.2.1 rfl
  · have hn := h.2.1
    omega

theorem matched_population (u : ℕ) :
    Fintype.card (Species (blockTrials (degreeSeq u)) (degreeSeq u))=population u := by
  simp [Fintype.card_prod,population,communitySize]

/-- The direction of the qualitative block prediction on the particular
matched sequence, even if it is required only eventually. -/
def SourceBlockDirection : Prop :=
  ∀ᶠ u in atTop, mainUnstructured .independent u ≤ mainBlock false u

theorem source_block_direction_false : ¬SourceBlockDirection := by
  intro h
  have hend := (may_block_reversal .independent false).2.2
  have hf : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [h,hend] with u hu hv
    exact (not_lt_of_ge hu) hv
  obtain ⟨_,hhh⟩ := hf.exists
  exact hhh

#print axioms source_block_direction_false
#print axioms may_block_reversal
#print axioms blockMask_weak_connected
#print axioms realized_mask

end
end May
