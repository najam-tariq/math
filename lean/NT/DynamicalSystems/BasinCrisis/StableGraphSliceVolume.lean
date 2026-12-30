import NT.DynamicalSystems.BasinCrisis.MatchedSliceVolume

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 1700000 in
/-- The exact intersections of stable graphs with horizontal
slices give positive lifted volume under local base and
cone-band hypotheses. The basin application must still
supply such a lifted piece of the selected physical plaque. -/
theorem lifted_volume_of_stable_graph_slices {L : LiftState→LiftState}
    (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ)
    {M : ℝ} (hM : 1≤M) (hDer : ∀ z∈S, ‖fderiv ℝ L z‖≤M)
    {W r b kappa aRadius : ℝ} (hW : 0<W) (hb : 1≤b) (hκ : 0<kappa)
    (hRad : 0<aRadius) (hrRoom : b*(2*aRadius)≤r) (hWidthRoom : 16*b*aRadius≤W)
    (E : Set LiftState) (hE : MeasurableSet E)
    (t : Set ℝ) (ht : 0<volume t) (v : ℝ→CenterVector) (z₀ : CenterVector)
    (hSlope : ∀ x∈t, ∀ y∈t, x<y → ‖v y-v x‖≤y-x)
    (hWidth : ∀ x∈t, ∀ y∈t, x<y → y-x≤W)
    (hCenter : ∀ x∈t, ‖v x-z₀‖≤aRadius)
    (hGraphs : ∀ x∈t, HasLiftedStableGraphAt L (x,v x) kappa r b E)
    (hTube : ∀ x∈t, ∀ j : ℕ, ∀ y : LiftState,
      ‖y-(L^[j]) (x,v x)‖≤4*b*aRadius → y∈S) :
    0<(volume : Measure LiftState) E := by
  let V := Metric.ball z₀ aRadius
  have hV : 0<(volume : Measure CenterVector) V := Metric.measure_ball_pos _ _ hRad
  let C := 4*b*aRadius
  let theta := exp (-kappa)
  have hC : 0≤C := by dsimp [C]; positivity
  have hCW : 4*C≤W := by dsimp [C]; linarith only [hWidthRoom]
  have hθ : 0≤theta := (exp_pos _).le
  have hθ' : theta<1 := exp_lt_one_iff.mpr (neg_neg_of_pos hκ)
  have hBase (x : ℝ) (hx : x∈t) (j : ℕ) : ((L^[j]) (x,v x))∈S :=
    hTube x hx j _ (by simpa only [sub_self,norm_zero] using hC)
  refine lifted_volume_of_matched_horizontal_slices hL hS hJet hRoom hM hDer
    hW hC hCW hθ hθ' E hE t ht V hV v hSlope hWidth hBase ?_
  intro z hz x hx
  have hz' : ‖z-z₀‖≤aRadius := (show ‖z-z₀‖<aRadius by
    simpa only [V,Metric.mem_ball,dist_eq_norm] using hz).le
  have hNear : ‖z-v x‖≤2*aRadius := by
    rw [show z-v x=(z-z₀)-(v x-z₀) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [hz',hCenter x hx])
  have hSmall := (mul_le_mul_of_nonneg_left hNear (zero_le_one.trans hb)).trans hrRoom
  obtain ⟨p,hp,hpZ,hpTrack⟩ := (hGraphs x hx).horizontal_slice z hSmall
  have hp' : p=(p.1,z) := Prod.ext rfl hpZ
  have hTrack (j : ℕ) : ‖(L^[j]) p-(L^[j]) (x,v x)‖≤C*theta^j := by
    have hJ := hpTrack j
    have hExp : exp (-kappa*(j:ℝ))=theta^j := by dsimp [theta]; rw [←exp_nat_mul,mul_comm]
    rw [hExp] at hJ
    refine hJ.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ _))
    dsimp [C]
    have h := mul_le_mul_of_nonneg_left hNear (zero_le_one.trans hb)
    nlinarith only [h]
  refine ⟨p.1,hp' ▸ hp,fun j => ?_,fun j => ?_⟩
  · rw [←hp']
    have hPow : theta^j≤1 := pow_le_one₀ hθ hθ'.le
    have hh := mul_le_mul_of_nonneg_left hPow hC
    rw [mul_one] at hh
    exact hTube x hx j _ ((hTrack j).trans hh)
  · rw [←hp',norm_sub_rev]
    exact hTrack j

#print axioms lifted_volume_of_stable_graph_slices

end
end BasinCrisis
