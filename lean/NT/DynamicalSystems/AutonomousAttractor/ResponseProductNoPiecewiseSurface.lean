import NT.DynamicalSystems.AutonomousAttractor.ResponseProductNoRegularCover
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductDiffeomorph

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

local instance : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace

local notation "IProd" => (𝓘(ℝ,ℝ×V))
local notation "IRoof" => (𝓘(ℝ,VT))
local notation "IGraph" => (𝓘(ℝ,SignedAttractorBase×ℝ))

/-- A regular C¹ piece of the actual product phase space, defined using
its manifold derivative, independently of any choice of flow box. -/
structure ProductRegularPiece where
  dimension : ℕ
  domain : Set (EuclideanPatch dimension)
  open_domain : IsOpen domain
  map : EuclideanPatch dimension→ProductPhaseSpace
  smooth : ContMDiffOn 𝓘(ℝ,EuclideanPatch dimension) IProd 1 map domain
  immersion : ∀ x∈domain, Injective (mfderiv 𝓘(ℝ,EuclideanPatch dimension) IProd map x)

def ProductRegularPiece.image (S : ProductRegularPiece) : Set ProductPhaseSpace := S.map '' S.domain

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "ψ" => responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)
local notation "C" => productRoof p β i hQ c hB hR
local notation "K" => productAttractor p β i hQ c hB hPulse hR
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "G" => productToRoof p β i hQ c hB hPulse hR
local notation "P" => signedProjection p β i hQ c (fun x => roof_mem_of_close hB (hR x))

/-- The actual compact attractor cannot be a countable union of regular
C¹ surface pieces. This includes pieces of mixed dimensions, and uses
the manifold derivatives of the original product, not a preferred
coordinate cover of the putative surface. -/
theorem productAttractor_not_piecewise_C1
    (hRough : ∀ x, ¬ LipschitzNear ψ x) (pieces : ℕ→ProductRegularPiece) :
    K≠⋃ n, (pieces n).image := by
  intro hCover
  letI : IsManifold IProd chartSmoothOrder ProductPhaseSpace := productPhase_isManifold
  let M := RoofClock.RoofSpace C
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  letI : IsManifold IRoof chartSmoothOrder M :=
    responseRoof_isManifold p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  have hOne : (1 : WithTop ℕ∞)≤chartSmoothOrder := by simp [chartSmoothOrder]
  have hF : ContMDiff IRoof IProd 1 F :=
    (roofToProduct_smooth p β i hQ c hB hPulse hR).of_le hOne
  have hG : ContMDiff IProd IRoof 1 G :=
    (productToRoof_smooth p β i hQ c hB hPulse hR).of_le hOne
  let center : VT := signedGraphCoordinates.symm (0,signedAttractorResponse p i 0)
  have hCenter : F (P center)∈K := by
    apply (productAttractor_mem_signed_response p i β hQ c hB hPulse hR center).2
    change (signedGraphCoordinates center).2=signedAttractorResponse p i (signedGraphCoordinates center).1
    rw [show signedGraphCoordinates center=(0,signedAttractorResponse p i 0) from
      signedGraphCoordinates.apply_symm_apply _]
  let e := signedChartInv p β i hQ c (fun x => roof_mem_of_close hB (hR x)) center
  have he : e.symm∈maximalAtlas IRoof chartSmoothOrder M := subset_maximalAtlas ⟨center,rfl⟩
  let U : Set ProductPhaseSpace := G ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage hG.continuous
  let toGraph (z : ProductPhaseSpace) := signedGraphCoordinates (e.symm (G z))
  let fromGraph (q : SignedAttractorBase×ℝ) := F (e (signedGraphCoordinates.symm q))
  have hGraphSmooth (z : ProductPhaseSpace) (hz : z∈U) : ContMDiffAt IProd IGraph 1 toGraph z := by
    have hChart : ContMDiffAt IRoof IRoof 1 e.symm (G z) :=
      (contMDiffAt_of_mem_maximalAtlas he hz).of_le hOne
    exact signedGraphCoordinates.contDiff.contMDiff.contMDiffAt.comp z
      (hChart.comp z hG.contMDiffAt)
  have hBackSmooth (z : ProductPhaseSpace) (hz : z∈U) :
      ContMDiffAt IGraph IProd 1 fromGraph (toGraph z) := by
    have hq : e.symm (G z)∈e.source := e.map_target hz
    have hChart : ContMDiffAt IRoof IRoof 1 e (e.symm (G z)) :=
      (contMDiffAt_symm_of_mem_maximalAtlas he hq).of_le hOne
    have hAlign : signedGraphCoordinates.symm (toGraph z)=e.symm (G z) :=
      signedGraphCoordinates.symm_apply_apply _
    have hA : ContMDiffAt IGraph IRoof 1 (e ∘ signedGraphCoordinates.symm) (toGraph z) :=
      hChart.comp_of_eq signedGraphCoordinates.symm.contDiff.contMDiff.contMDiffAt hAlign
    exact hF.contMDiffAt.comp _ hA
  have hInv (z : ProductPhaseSpace) (hz : z∈U) : fromGraph (toGraph z)=z := by
    change F (e (signedGraphCoordinates.symm (signedGraphCoordinates (e.symm (G z)))))=z
    rw [signedGraphCoordinates.symm_apply_apply,e.right_inv hz,roofToProduct_productToRoof]
  have hInjective (z : ProductPhaseSpace) (hz : z∈U) :
      Injective (mfderiv IProd IGraph toGraph z) := by
    have hEv : ∀ᶠ w in 𝓝 z, w∈U := hU.mem_nhds hz
    have hLoc : fromGraph ∘ toGraph =ᶠ[𝓝 z] id :=
      hEv.mono (fun w hw => hInv w hw)
    have hD : mfderiv IProd IProd (fromGraph ∘ toGraph) z=mfderiv IProd IProd id z :=
      hLoc.mfderiv_eq
    rw [mfderiv_comp z ((hBackSmooth z hz).mdifferentiableAt one_ne_zero)
      ((hGraphSmooth z hz).mdifferentiableAt one_ne_zero),mfderiv_id] at hD
    have hl : LeftInverse (mfderiv IGraph IProd fromGraph (toGraph z)) (mfderiv IProd IGraph toGraph z) :=
      fun v => DFunLike.congr_fun hD v
    exact hl.injective
  let restrictPiece (n : ℕ) : RegularGraphPiece SignedAttractorBase :=
    let S := pieces n
    { dimension := S.dimension
      domain := S.domain ∩ S.map ⁻¹' U
      open_domain := S.smooth.continuousOn.isOpen_inter_preimage S.open_domain hU
      map := toGraph ∘ S.map
      smooth := by
        intro x hx
        have h := (hGraphSmooth (S.map x) hx.2).comp x
          (S.smooth.contMDiffAt (S.open_domain.mem_nhds hx.1))
        exact h.contDiffAt.contDiffWithinAt
      immersion := by
        intro x hx
        have hF' := (S.smooth.contMDiffAt (S.open_domain.mem_nhds hx.1)).mdifferentiableAt one_ne_zero
        have hG' := (hGraphSmooth (S.map x) hx.2).mdifferentiableAt one_ne_zero
        rw [← mfderiv_eq_fderiv, mfderiv_comp x hG' hF']
        exact (hInjective (S.map x) hx.2).comp (S.immersion x hx.1) }
  have hSub (n : ℕ) :
      (restrictPiece n).image⊆signedLocalAttractor p β i hQ c hB hPulse hR center := by
    rintro _ ⟨x,hx,rfl⟩
    let S := pieces n
    have hx' : x∈S.domain ∧ S.map x∈U := hx
    let z := S.map x
    have hz : z∈K := hCover.symm ▸ mem_iUnion.2 ⟨n,⟨x,hx'.1,rfl⟩⟩
    refine ⟨e.symm (G z),⟨e.map_target hx'.2,?_⟩,rfl⟩
    change F (e (e.symm (G z)))∈K
    rw [e.right_inv hx'.2,roofToProduct_productToRoof]
    exact hz
  apply signedLocalAttractor_no_countable_regular_cover p β i hQ c hB hPulse hR hRough center hCenter
    restrictPiece hSub
  rintro _ ⟨q,⟨hq,hqK⟩,rfl⟩
  have hzK : F (P q)∈⋃ n, (pieces n).image := hCover ▸ hqK
  obtain ⟨n,hn⟩ := mem_iUnion.1 hzK
  obtain ⟨x,hx,hxEq⟩ := hn
  have hMem : (pieces n).map x∈U := by
    change G ((pieces n).map x)∈e.target
    rw [hxEq,productToRoof_roofToProduct]
    exact e.map_source hq
  refine mem_iUnion.2 ⟨n,⟨x,⟨hx,hMem⟩,?_⟩⟩
  change signedGraphCoordinates (e.symm (G ((pieces n).map x)))=signedGraphCoordinates q
  rw [hxEq,productToRoof_roofToProduct]
  exact congrArg signedGraphCoordinates (e.left_inv hq)

#print axioms productAttractor_not_piecewise_C1

end
end AutonomousStrange.BaseProjective
