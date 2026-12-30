import NT.DynamicalSystems.BasinCrisis.PrefixNormalizedExpansion

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

set_option maxHeartbeats 800000 in
/-- Exact joint samples along a longer prefix retain a geometric error in
the additional observation time, regardless of the initial seed width. -/
theorem coupled_joint_history_sample_after_prefix
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi)
    (W : SeedInterval) (R : Set (HistoryCharts (BandState lo hi))) (hR : MeasurableSet R)
    (m n : ℕ) (hKeep : PresentChartPropertyAt L z lo hi R (m+n) W)
    {w : ℝ} (hWidth : ((L^[m]) (W.right,z)).1-((L^[m]) (W.left,z)).1=w)
    (hn : 2≤(Λ^n*Real.exp (-(((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)*w)))*w) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let e : HistoryCharts X × PlaqueInterval→ℕ→X := chartEvaluation
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval))≤(ζ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval))≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i < m+n, (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt (bandDynamics F lo hi hIn) Λ i)ᶜ)=0) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∃ common r s : Measure (ℕ→X),
        (bandRecordLaw F hF lo hi hIn z hz (m+n) W : Measure _)=common+r ∧
        (ζ : Measure (HistoryCharts X × PlaqueInterval)).map e=common+s ∧ r univ≤ENNReal.ofReal (2/((Λ^n*Real.exp (-(δ*w)))*w)) ∧ s univ≤ENNReal.ofReal (2/((Λ^n*Real.exp (-(δ*w)))*w)) := by
  let g (k : ℕ) (t : ℝ) := ((L^[k]) (t,z)).1
  let C := (Hₓ+A*(2*H/(Λ^2-A-B)))/Λ
  have hK (n : ℕ) (x : ℝ) : (L^[n]) (x,z)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[n]) (x,z))∈physicalWindow lo hi
    rw [hLift.iterate_right n]
    exact (hIn.iterate n) hz
  obtain ⟨J,h₀,hg,hStep,hJ,hLog⟩ :=
    lifted_horizontal_jacobian_sharp L hL D hHₓ hHorizontal z hK
  have hC : 0≤C := div_nonneg (add_nonneg hHₓ (mul_nonneg D.horizontalCross_nonneg
    (div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) (by linarith only [D.curvature_room]))))
      (zero_lt_one.trans D.expander).le
  have hw : g m W.right-g m W.left=w := hWidth
  have h := complete_prefix_cut_normalized_loss g J D.expander hC h₀ hg hStep hJ hLog W m n
  dsimp only at h
  rw [hw] at h
  obtain ⟨hSpan,a,b,_,_,_,ha,hb,hLoss⟩ := h hn
  exact coupled_joint_history_sample_of_trim L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz
    W R hR (m+n) hKeep _ (Or.inr ⟨hSpan,a,b,ha,hb,hLoss⟩)

#print axioms coupled_joint_history_sample_after_prefix

end
end BasinCrisis
