import NT.MathematicalPhysics.Aklt.CoarseOneNeighbor

open Finset MeasureTheory
open scoped BigOperators

namespace AKLT

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

theorem normalizedVariation_self (f : S → ℝ) : normalizedVariation μ f f=0 := by
  simp [normalizedVariation]

theorem normalizedVariation_triangle {f g h : S → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    normalizedVariation μ f h ≤ normalizedVariation μ f g+normalizedVariation μ g h := by
  let F (x : S) := f x/(∫ y, f y ∂μ)
  let G (x : S) := g x/(∫ y, g y ∂μ)
  let H (x : S) := h x/(∫ y, h y ∂μ)
  have hF : Integrable F μ := hf.div_const _
  have hG : Integrable G μ := hg.div_const _
  have hH : Integrable H μ := hh.div_const _
  have hle : (∫ x, |F x-H x| ∂μ) ≤ (∫ x, |F x-G x| ∂μ)+(∫ x, |G x-H x| ∂μ) := by
    have h₁ : Integrable (fun x => |F x-G x|) μ := (hF.sub hG).abs
    have h₂ : Integrable (fun x => |G x-H x|) μ := (hG.sub hH).abs
    rw [←integral_add h₁ h₂]
    exact integral_mono (hF.sub hH).abs ((hF.sub hG).abs.add (hG.sub hH).abs)
      (fun x => abs_sub_le (F x) (G x) (H x))
  change (∫ x, |F x-H x| ∂μ)/2 ≤ (∫ x, |F x-G x| ∂μ)/2+(∫ x, |G x-H x| ∂μ)/2
  linarith

namespace CoarseRegion

variable {d : ℕ}

noncomputable def hubNeighbors (U : Finset (Base d)) (v : HubSlots U) : Finset (HubSlots U) := by
  classical
  exact (incidentChains U v).image (otherHub U v)

noncomputable def influenceEntry (U : Finset (Base d)) (r : ℕ) (v a : HubSlots U) : ℝ := by
  classical
  exact if a∈hubNeighbors U v then 2*|coarseCoupling d r|/(1-|coarseCoupling d r|) else 0

theorem influenceEntry_nonneg (U : Finset (Base d)) (r : ℕ) (v a : HubSlots U) :
    0 ≤ influenceEntry U r v a := by
  classical
  unfold influenceEntry
  split_ifs
  · exact div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (sub_nonneg.mpr (coarseCoupling_lt_one d r).le)
  · exact le_rfl

theorem influenceEntry_row (U : Finset (Base d)) (v : HubSlots U) :
    ∑ a : HubSlots U, influenceEntry U (8*(d+1)) v a ≤ 1/2 := by
  classical
  let η := 2*|coarseCoupling d (8*(d+1))|/(1-|coarseCoupling d (8*(d+1))|)
  change (∑ a : HubSlots U, if a∈hubNeighbors U v then η else 0) ≤ _
  rw [←sum_filter]
  have hf : univ.filter (fun a => a∈hubNeighbors U v) = hubNeighbors U v := by ext a; simp
  rw [hf,sum_const,hubNeighbors,card_image_of_injOn (otherHub_injOn U v)]
  simpa only [sum_const] using incident_influence_row U v

/-- Changing an arbitrary set of incident spins costs at most the sum
of the checked one-neighbor influences at the disagreement sites. -/
theorem oneHub_weightedHamming (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (h h' : HubDirections U) :
    normalizedVariation sphereUniform (oneHubWeight U r h v) (oneHubWeight U r h' v) ≤
      ∑ a : HubSlots U, if h a=h' a then 0 else influenceEntry U r v a := by
  classical
  let S := hubNeighbors U v
  let cost (a : HubSlots U) := if h a=h' a then 0 else influenceEntry U r v a
  let patch (T : Finset (HubSlots U)) (a : HubSlots U) := if a∈T then h' a else h a
  let W (p : HubDirections U) := oneHubWeight U r p v
  have hW (p : HubDirections U) : Integrable (W p) sphereUniform :=
    sphere_integrable_continuous (oneHubWeight_continuous U r p v)
  have hzero : patch ∅=h := by funext a; simp [patch]
  have hs (T : Finset (HubSlots U)) (ht : T⊆S) :
      normalizedVariation sphereUniform (W h) (W (patch T)) ≤ ∑ a∈T, cost a := by
    induction T using Finset.induction_on with
    | empty => rw [hzero,normalizedVariation_self,sum_empty]
    | @insert a T ha ih =>
      have hTa : T⊆S := (subset_insert a T).trans ht
      have haS : a∈S := ht (mem_insert_self a T)
      have hstep :
          normalizedVariation sphereUniform (W (patch T)) (W (patch (insert a T))) ≤ cost a := by
        by_cases he : h a=h' a
        · have heq : patch T=patch (insert a T) := by
            funext b
            by_cases hb : b=a
            · subst b; simp [patch,ha,he]
            · simp [patch,hb]
          rw [←heq,normalizedVariation_self]
          simp [cost,he]
        · change a∈(incidentChains U v).image (otherHub U v) at haS
          obtain ⟨c,hc,rfl⟩ := mem_image.mp haS
          have haS' : otherHub U v c∈hubNeighbors U v := mem_image.mpr ⟨c,hc,rfl⟩
          simp only [cost,he,if_false,influenceEntry,haS',if_true]
          apply oneHub_actual_neighbor_influence U r v _ _ c hc
          intro b hb
          simp [patch,hb]
      rw [sum_insert ha,add_comm (cost a)]
      exact (normalizedVariation_triangle (hW _) (hW _) (hW _)).trans (add_le_add (ih hTa) hstep)
  have hlast : W (patch S) = W h' := by
    funext w
    apply prod_congr rfl
    intro c hc
    have hm : otherHub U v c∈S := mem_image.mpr ⟨c,hc,rfl⟩
    simp [patch,hm]
  have hsum : ∑ a∈S, cost a ≤ ∑ a : HubSlots U, cost a := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro a _ _
    by_cases he : h a=h' a
    · simp [cost,he]
    · simpa [cost,he] using influenceEntry_nonneg U r v a
  change normalizedVariation sphereUniform (W h) (W h') ≤ _
  rw [←hlast]
  exact (hs S (Subset.refl _)).trans hsum

#print axioms influenceEntry_row
#print axioms oneHub_weightedHamming

end CoarseRegion
end AKLT
