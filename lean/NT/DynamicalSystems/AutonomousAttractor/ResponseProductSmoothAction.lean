import NT.DynamicalSystems.AutonomousAttractor.ResponseProductDiffeomorph

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)
local notation "IRoof" => (𝓘(ℝ,VT))
local notation "IProduct" => (𝓘(ℝ,ℝ×V))
local notation "ITime" => (𝓘(ℝ,ℝ))
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "G" => productToRoof p β i hQ c hB hPulse hR

/-- The actual product time action transported by the verified
diffeomorphism. It keeps the physical time parameter unchanged. -/
def productTime (t : ℝ) (z : ProductPhaseSpace) : ProductPhaseSpace :=
  F ((C).topologicalTime t (G z))

theorem productTime_trajectory (v : ℝ×V) (t : ℝ) :
    productTime p β i hQ c hB hPulse hR t (passageProject v) =
      passageProject (completePassageTrajectory p β i hQ c hB hPulse hR v t) :=
  (completePassageTrajectory_conjugate p β i hQ c hB hPulse hR v t).symm

theorem productTime_conjugacy (t : ℝ) (z : M) :
    productTime p β i hQ c hB hPulse hR t (F z)=F ((C).topologicalTime t z) := by
  rw [productTime,productToRoof_roofToProduct]

include p β i Q hQ c B hB hPulse hR in
/-- The transported time maps form a complete ℝ-action on the literal
product space. -/
@[implicit_reducible] def productFlowAction : AddAction ℝ ProductPhaseSpace where
  vadd := productTime p β i hQ c hB hPulse hR
  zero_vadd z := by
    change F ((0:ℝ) +ᵥ G z)=z
    rw [zero_vadd,roofToProduct_productToRoof]
  add_vadd t u z := by
    change F ((t+u) +ᵥ G z)=F (t +ᵥ G (F (u +ᵥ G z)))
    rw [productToRoof_roofToProduct,add_vadd]

set_option maxHeartbeats 700000 in
/-- The product action is jointly smooth in physical time and the initial
point because both sides of the explicit identification are smooth. -/
theorem productTime_smooth :
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    ContMDiff ((ITime).prod IProduct) IProduct chartSmoothOrder
      (uncurry (productTime p β i hQ c hB hPulse hR)) := by
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  have hF : ContMDiff IRoof IProduct chartSmoothOrder F := roofToProduct_smooth p β i hQ c hB hPulse hR
  have hG : ContMDiff IProduct IRoof chartSmoothOrder G := productToRoof_smooth p β i hQ c hB hPulse hR
  have hT : ContMDiff ((ITime).prod IRoof) IRoof chartSmoothOrder (uncurry (C).topologicalTime) :=
    responseRoof_smooth_time p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  let coords (z : ℝ×ProductPhaseSpace) := (z.1,G z.2)
  have hPair : ContMDiff ((ITime).prod IProduct) ((ITime).prod IRoof) chartSmoothOrder coords :=
    contMDiff_fst.prodMk (hG.comp contMDiff_snd)
  have hMid : ContMDiff ((ITime).prod IProduct) IRoof chartSmoothOrder
      (uncurry (C).topologicalTime ∘ coords) := hT.comp hPair
  exact hF.comp hMid

/-- This very product action follows the verified periodic field in flat
coordinates, rather than merely having the right setwise section return. -/
theorem productTime_deriv_flat_chart (v : ℝ×V) (t : ℝ) :
    let z := passageProject v
    let γ := completePassageTrajectory p β i hQ c hB hPulse hR v
    HasDerivAt (fun r => (productChartInv (γ t)).symm (productTime p β i hQ c hB hPulse hR r z))
      (productVectorCoefficients p β i Q c (productTime p β i hQ c hB hPulse hR t z)) t := by
  let γ := completePassageTrajectory p β i hQ c hB hPulse hR v
  have h := completePassageTrajectory_deriv p β i hQ c hB hPulse hR v t
  dsimp only
  rw [productTime_trajectory,productVectorCoefficients_lift]
  apply h.congr_of_eventuallyEq
  have hBall : ∀ᶠ r : ℝ in 𝓝 t, γ r ∈ Metric.ball (γ t) (1/4) :=
    h.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  filter_upwards [hBall] with r hr
  rw [productTime_trajectory]
  exact (productChartInv (γ t)).left_inv hr

#print axioms productTime_trajectory
#print axioms productFlowAction
#print axioms productTime_smooth
#print axioms productTime_deriv_flat_chart

end
end AutonomousStrange.BaseProjective
