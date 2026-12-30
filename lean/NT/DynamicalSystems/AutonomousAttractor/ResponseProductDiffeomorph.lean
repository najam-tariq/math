import NT.DynamicalSystems.AutonomousAttractor.ResponseProductIdentificationSmooth
import NT.DynamicalSystems.AutonomousAttractor.ResponsePassageClockInverseSmooth
import Mathlib.Geometry.Manifold.Diffeomorph

namespace AutonomousStrange.BaseProjective

open Function Filter Set IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)
local notation "P" => signedProjection p β i hQ c (fun x => roof_mem_of_close hB (hR x))
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "IRoof" => (𝓘(ℝ,VT))
local notation "IProduct" => (𝓘(ℝ,ℝ×V))

theorem passageProject_contMDiff :
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    ContMDiff IProduct IProduct chartSmoothOrder passageProject := by
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  letI : IsManifold IProduct chartSmoothOrder ProductPhaseSpace := productPhase_isManifold
  intro z
  have he : (productChartInv z).symm ∈ maximalAtlas IProduct chartSmoothOrder ProductPhaseSpace :=
    subset_maximalAtlas ⟨z,rfl⟩
  exact contMDiffAt_symm_of_mem_maximalAtlas he (by
    change z∈Metric.ball z (1/4)
    exact Metric.mem_ball_self (by norm_num))

/-- A signed representative of the product point before reducing its
four circular coordinates. -/
def signedRoofToProduct (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (z : VT) : ℝ×V :=
  passageLift p β i ((phaseCoordinates Q c hB hPulse hR z).2,z.1)

include hQ in
theorem signedRoofToProduct_contDiff :
    ContDiff ℝ chartSmoothOrder (signedRoofToProduct p β i Q c hB hPulse hR) :=
  (passageLift_contDiff p β i).comp
    ((phaseCoordinates_contDiff hQ c hB hPulse hR).snd.prodMk contDiff_fst)

theorem roofToProduct_proj_smoothAt (v : V) (s : ℝ) (hs : s∈Ico 0 (cosineRoof Q c v.1.2)) :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    ContMDiffAt IRoof IProduct chartSmoothOrder (F ∘ P) (v,s) := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  have hP : ContMDiff IProduct IProduct chartSmoothOrder passageProject := passageProject_contMDiff
  rcases eq_or_lt_of_le hs.1 with h|h
  · have hv : (v,s)∈{z : VT | z.2∈Ioo (-1/4:ℝ) (1/4)} := by
      change s∈Ioo (-1/4:ℝ) (1/4)
      rw [← h]
      norm_num
    have hN : ∀ᶠ z : VT in 𝓝 (v,s), z.2∈Ioo (-1/4:ℝ) (1/4) :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds hv
    have hS : ContDiff ℝ chartSmoothOrder (fun z : VT => (z.2,z.1)) :=
      contDiff_snd.prodMk contDiff_fst
    apply (hP.contMDiffAt.comp (v,s) hS.contMDiff.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hN] with z hz
    change F (P z) = passageProject (z.2,z.1)
    rw [← productToRoof_seam p β i hQ c hB hPulse hR hz z.1,roofToProduct_productToRoof]
  · have hL : ∀ᶠ z : VT in 𝓝 (v,s), 0<z.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds h)
    have hT : Continuous (fun z : VT => cosineRoof Q c z.1.1.2) :=
      (cosineRoof_smooth hQ c).continuous.comp continuous_fst.fst.snd
    have hU : ∀ᶠ z : VT in 𝓝 (v,s), z.2<cosineRoof Q c z.1.1.2 :=
      continuous_snd.continuousAt.eventually_lt hT.continuousAt hs.2
    have hS : ContDiffAt ℝ chartSmoothOrder (signedRoofToProduct p β i Q c hB hPulse hR) (v,s) :=
      (signedRoofToProduct_contDiff p β i hQ c hB hPulse hR).contDiffAt
    apply (hP.contMDiffAt.comp (v,s) hS.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hL,hU] with z hl hu
    exact roofToProduct_normalize_of_passage p β i hQ c hB hPulse hR z.1 z.2 ⟨hl.le,hu⟩

/-- Signed roof coordinates and collared product phase coordinates give
the same smooth structure, including at the seam. -/
theorem roofToProduct_smooth :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    ContMDiff IRoof IProduct chartSmoothOrder F := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  letI : IsManifold IRoof chartSmoothOrder M :=
    responseRoof_isManifold p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  intro x
  obtain ⟨v,hv⟩ := reduceSection_openQuotient.surjective x.val.1
  let w : VT := (v,x.val.2)
  let e := (signedChartInv p β i hQ c (fun x => roof_mem_of_close hB (hR x)) w).symm
  have hP : P w=x := by
    apply RoofClock.RoofSpace.ext
    change (C).move 0 (reduceSection v,x.val.2)=x.val
    rw [hv]
    exact (C).move_zero x.val x.inRoof
  have hx : x∈e.source := by
    change x∈P '' Metric.ball w (1/4)
    exact ⟨w,Metric.mem_ball_self (by norm_num),hP⟩
  have heA : e∈maximalAtlas IRoof chartSmoothOrder M :=
    subset_maximalAtlas (signedChart_mem_atlas p β i hQ c (fun x => roof_mem_of_close hB (hR x)) w)
  have he := contMDiffAt_of_mem_maximalAtlas heA hx
  have hw : e x=w := by
    rw [← hP]
    exact e.symm.left_inv (Metric.mem_ball_self (by norm_num))
  have hs : x.val.2∈Ico 0 (cosineRoof Q c v.1.2) := by
    have hxR := x.inRoof
    change 0≤x.val.2 ∧ x.val.2<(C).roof x.val.1 at hxR
    rwa [← hv,productRoof_reduce] at hxR
  have h := roofToProduct_proj_smoothAt p β i hQ c hB hPulse hR v x.val.2 hs
  change ContMDiffAt IRoof IProduct chartSmoothOrder (F ∘ P) w at h
  rw [← hw] at h
  apply (h.comp x he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  change F y=F (P (e y))
  exact congrArg F (e.left_inv hy).symm

/-- The abstract response suspension and the specified product manifold
are diffeomorphic through the explicit passage realization. -/
def responseProductDiffeomorph :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    Diffeomorph IRoof IProduct M ProductPhaseSpace chartSmoothOrder := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  exact ⟨responseProductEquiv p β i hQ c hB hPulse hR,
    roofToProduct_smooth p β i hQ c hB hPulse hR,productToRoof_smooth p β i hQ c hB hPulse hR⟩

#print axioms roofToProduct_proj_smoothAt
#print axioms roofToProduct_smooth
#print axioms responseProductDiffeomorph

end
end AutonomousStrange.BaseProjective
