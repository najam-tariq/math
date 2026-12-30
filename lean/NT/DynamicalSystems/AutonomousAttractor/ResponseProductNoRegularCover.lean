import NT.DynamicalSystems.AutonomousAttractor.ResponseProductAttractorRough
import NT.DynamicalSystems.AutonomousAttractor.RoughGraphNoRegularCover

namespace AutonomousStrange.BaseProjective

open Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

abbrev SignedAttractorBase := (ℝ×ℝ)×(ℝ×ℝ)

/-- In the signed lift, put the response height last. The first pair
consists of the two coordinates of the original projective base. -/
def signedGraphCoordinates : VT ≃L[ℝ] SignedAttractorBase×ℝ :=
  (show VT ≃ₗ[ℝ] SignedAttractorBase×ℝ from
    { toFun := fun q => (((q.1.1.1,q.1.2.1),(q.1.1.2,q.2)),q.1.2.2)
      invFun := fun w => (((w.1.1.1,w.1.2.1),(w.1.1.2,w.2)),w.1.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem signedBase_volume_haar : (volume : Measure SignedAttractorBase).IsAddHaarMeasure := by
  let μ : Measure ℝ := volume
  letI : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℝ).IsAddHaarMeasure)
  letI : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ μ
  exact Measure.prod.instIsAddHaarMeasure (μ.prod μ) (μ.prod μ)

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "ψ" => responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)
local notation "h" => signedAttractorResponse p i
local notation "K" => productAttractor p β i hQ c hB hPulse hR
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "P" => signedProjection p β i hQ c (fun x => roof_mem_of_close hB (hR x))

theorem continuous_signedAttractorResponse : Continuous h := by
  have hψ : Continuous ψ := responseGraph_continuous (baseReturn p)
    (responseChoiceRho_pos i).le (responseChoiceRho_lt_one i) (continuous_choice_force i)
    (responseChoiceOn_bound i Prod.fst Prod.snd)
  exact hψ.comp (baseTorusCover_openQuotient.continuous.comp continuous_fst)

/-- The exact local graph of the actual product attractor in a signed
flow box, with its four base coordinates listed first. -/
def signedLocalAttractor (center : VT) : Set (SignedAttractorBase×ℝ) :=
  signedGraphCoordinates '' {q | q∈Metric.ball center (1/4) ∧ F (P q)∈K}

theorem signedLocalAttractor_subset_heightGraph (center : VT) :
    signedLocalAttractor p β i hQ c hB hPulse hR center⊆heightGraph h := by
  rintro _ ⟨q,⟨_,hq⟩,rfl⟩
  exact (productAttractor_mem_signed_response p i β hQ c hB hPulse hR q).1 hq

theorem signedLocalAttractor_volume_zero (center : VT) :
    (volume : Measure (SignedAttractorBase×ℝ)) (signedLocalAttractor p β i hQ c hB hPulse hR center)=0 :=
  measure_mono_null (signedLocalAttractor_subset_heightGraph p β i hQ c hB hPulse hR center)
    (heightGraph_product_measure_zero h (continuous_signedAttractorResponse p i).measurable volume)

/-- Every signed flow box centered on the actual attractor contains an
open part of its four-dimensional graph. No countable family of
regular C¹ pieces in that box can cover this graph. -/
theorem signedLocalAttractor_no_countable_regular_cover
    (hRough : ∀ x, ¬ LipschitzNear ψ x)
    (center : VT) (hCenter : F (P center)∈K)
    (piece : ℕ→RegularGraphPiece SignedAttractorBase)
    (hPiece : ∀ n, (piece n).image⊆signedLocalAttractor p β i hQ c hB hPulse hR center) :
    ¬ signedLocalAttractor p β i hQ c hB hPulse hR center⊆⋃ n, (piece n).image := by
  letI := signedBase_volume_haar
  let graph (x : SignedAttractorBase) := (x,h x)
  let lift (x : SignedAttractorBase) := signedGraphCoordinates.symm (graph x)
  let O := lift ⁻¹' Metric.ball center (1/4)
  have hLift : Continuous lift :=
    signedGraphCoordinates.symm.continuous.comp (continuous_id.prodMk (continuous_signedAttractorResponse p i))
  have hO : IsOpen O := Metric.isOpen_ball.preimage hLift
  have hBase : lift (signedGraphCoordinates center).1=center := by
    have he : (signedGraphCoordinates center).2=h (signedGraphCoordinates center).1 :=
      (productAttractor_mem_signed_response p i β hQ c hB hPulse hR center).1 hCenter
    unfold lift graph
    rw [← he,Prod.eta,signedGraphCoordinates.symm_apply_apply]
  have hNonempty : O.Nonempty :=
    ⟨(signedGraphCoordinates center).1,by
      change lift (signedGraphCoordinates center).1∈Metric.ball center (1/4)
      rw [hBase]
      exact Metric.mem_ball_self (by norm_num)⟩
  have hOpenGraph : graph '' O⊆signedLocalAttractor p β i hQ c hB hPulse hR center := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨lift x,⟨hx,?_⟩,(signedGraphCoordinates.apply_symm_apply _)⟩
    apply (productAttractor_mem_signed_response p i β hQ c hB hPulse hR (lift x)).2
    change (signedGraphCoordinates (lift x)).2=h (signedGraphCoordinates (lift x)).1
    simp only [lift,signedGraphCoordinates.apply_symm_apply,graph]
  intro hCover
  apply not_countable_cover_of_rough_graph (μ := (volume : Measure SignedAttractorBase))
    (signedAttractorResponse_nowhere_lipschitz p i hRough) hO hNonempty piece _ (hOpenGraph.trans hCover)
  intro n q hq
  exact signedLocalAttractor_subset_heightGraph p β i hQ c hB hPulse hR center
    ((hPiece n) ⟨q,hq,rfl⟩)

/-- The attractor contains an injective interval of passage heights. -/
theorem productAttractor_infinite : (K).Infinite := by
  let q := sectionGraphPoint p i (0,0)
  let J (s : ℝ) := F ((C).normalize (q,s))
  let I := Ioo (0:ℝ) (1/2)
  have hGraph : q∈sectionGraph p i := mem_range_self _
  have hIn (s : ℝ) (hs : s∈I) : InRoof (C).roof (q,s) :=
    ⟨hs.1.le,hs.2.trans_le ((C).lower_le q)⟩
  have hMap : MapsTo J I K := by
    intro s hs
    refine ⟨(C).normalize (q,s),?_,rfl⟩
    exact (productRoof_normalize_mem_suspendedGraph p β i hQ c hB hR _).2 hGraph
  have hInj : InjOn J I := by
    intro s hs t ht hEq
    have he : (C).normalize (q,s)=(C).normalize (q,t) :=
      (responseProductHomeomorph p β i hQ c hB hPulse hR).injective hEq
    have h' := congrArg RoofClock.RoofSpace.val he
    change (C).move 0 (q,s)=(C).move 0 (q,t) at h'
    rw [(C).move_zero _ (hIn s hs),(C).move_zero _ (hIn t ht)] at h'
    exact congrArg Prod.snd h'
  apply infinite_of_injOn_mapsTo hInj hMap
  intro hFinite
  have h0 := hFinite.measure_zero (volume : Measure ℝ)
  change volume (Ioo (0:ℝ) (1/2))=0 at h0
  rw [Real.volume_Ioo,sub_zero] at h0
  exact (ENNReal.ofReal_pos.2 (by norm_num : (0:ℝ)<1/2)).ne' h0

#print axioms signedLocalAttractor_no_countable_regular_cover
#print axioms signedLocalAttractor_volume_zero
#print axioms productAttractor_infinite

end
end AutonomousStrange.BaseProjective
