import NT.DynamicalSystems.BasinCrisis.NewtonMovingBarrierBandTransfer

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

set_option maxHeartbeats 1900000 in
/-- Critical trapping for the original normalized physical map at
the continued circle parameters. A single choice of edge radius
and error threshold works for the stated uniform budgets. The
proof only uses the smooth extension on the unchanged shifted band. -/
theorem actual_normalized_critical_trapping_uniform
    {k : ℕ} {δ ε η ρ : ℝ}
    (param : GoodParameters ε η ρ) {Dr B M c K : ℝ}
    (hεD : ε*Dr<1) (hB : 0 ≤ B) (hM : 0 ≤ M) (hc : 0 ≤ c) (hKb : 0 ≤ K)
    (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤Dr) :
    ∃ r e₀ : ℝ, 0<r ∧ r≤1/6 ∧ 0<e₀ ∧
      ∀ {s α D : ℝ} {x : NewtonLimitState s} {w τ : ℝ},
      ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
        (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (_hReal : x.Real)
        (hRoom : dist x (newtonActiveSeed s α) ≤ D) (_hdb : D < b.rIn)
        (_hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
        (L : PhysicalSheetInput→LiftState)
        (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
        (_hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
        (_hS : ∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1)
        (_hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
        (_hUnit : ∀ θ, HasDerivAt
          (fun y : ℝ => (Y.normalizedBarrierMap hs hd hRoom L S.graph (0,θ,y)).2.2) 1 0),
      let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
      let ref := referenceRealLift k δ x.2.2.2.2.re ε η 0
      ∀ {l : ℝ→ℝ}, ContDiff ℝ 2 l →
        (∀ θ, movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ) →
      ∀ {e : ℝ}, e∈Icc 0 e₀ →
        D+Real.exp D*(highTop+K*e)<b.rIn →
        (∀ θ, |l θ|≤K*e) → (∀ θ, |deriv l θ|≤K*e) → (∀ θ, |deriv (deriv l) θ|≤c) →
        (∀ θ z, |z|≤r → ‖fderiv ℝ G (movingBarrierBottomInput l θ z)‖≤B) →
        (∀ θ z, |z|≤r → ‖sheetSecond G (movingBarrierBottomInput l θ z)‖≤M) →
        (∀ θ z, |z|≤r → let p := movingBarrierBottomInput l θ z
          ‖sheetSecond G p-sheetSecond ref p‖≤e) →
        (∀ z θ y, |z|≤1/2 → y∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (z,θ,y)
          ‖G p-ref p‖≤e) →
        (∀ z θ y, |z|≤1/2 → y∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (z,θ,y)
          ‖fderiv ℝ G p-fderiv ℝ ref p‖≤e) →
        (∃ q : ℝ, 0<q ∧ ∀ z θ, |z|≤1/2 → q*z^2≤ shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0) ∧
        ∀ z θ y, |z|≤1/2 → y∈Icc 0 highTop →
          shiftedFeedbackHeight G (movingBarrierGraph l) z θ y∈Ico 0 highTop ∧
          (shiftedFeedbackHeight G (movingBarrierGraph l) z θ y=0 ↔ z=0 ∧ y=0) := by
  obtain ⟨r,e₀,hr,hr₁,he₀,hRobust⟩ := literal_reference_small_error_critical_trapping_uniform_angle
    k δ param hεD hB hM hc hKb hD
  refine ⟨r,e₀,hr,hr₁,he₀,?_⟩
  intro s α D x w τ b Y hs hd hReal hRoom hdb hSmall L S hF hS hK hUnit
  dsimp only
  intro l hl hSlope e he hWidth hℓ hℓ₁ hℓ₂ hNearB hNearM hNear₂ hNear₀ hNear₁
  let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
  let F := Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph
  let ref := referenceRealLift k δ x.2.2.2.2.re ε η 0
  obtain ⟨hAxis,_⟩ := Y.normalizedBarrierMap_critical_axis b hs hd hRoom hdb hReal hSmall
    L S hF hS hK hUnit
  have hSmooth := Y.normalizedBarrierMap_contDiff hs hd hReal hRoom hSmall hF S.smooth
  have hSmooth₂ : ContDiff ℝ 2 F := hSmooth.of_le (by norm_num)
  have hGerm (z θ y : ℝ) (hy : y∈Icc 0 highTop) :
      F =ᶠ[𝓝 (barrierUnshift (movingBarrierGraph l) (z,θ,y))] G :=
    Y.normalizedBarrierMap_shifted_band_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η)
      b hs hd hReal hRoom L S.graph S.smooth.continuous hℓ hWidth z θ y hy
  have h0H : (0:ℝ)∈Icc 0 highTop := by constructor <;> norm_num
  have hBottom (z θ : ℝ) : F =ᶠ[𝓝 (movingBarrierBottomInput l θ z)] G := by
    have hh := hGerm z θ 0 h0H
    simpa only [barrierUnshift,movingBarrierGraph,movingBarrierBottomInput,zero_add] using hh
  have hSlope' (θ : ℝ) : movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ := by
    have hh := hBottom 0 θ
    simp only [movingBarrierBottomInput,movingBarrierProfile_zero,zero_mul] at hh
    unfold movingBarrierMultiplier movingBarrierForcing
    rw [hh.fderiv_eq]
    exact hSlope θ
  have h2B (z θ : ℝ) :
      sheetSecond F (movingBarrierBottomInput l θ z)=sheetSecond G (movingBarrierBottomInput l θ z) :=
    (hBottom z θ).fderiv.fderiv_eq
  have hBoundsB (θ z : ℝ) (hz : |z|≤r) : ‖fderiv ℝ F (movingBarrierBottomInput l θ z)‖≤B := by
    rw [(hBottom z θ).fderiv_eq]
    exact hNearB θ z hz
  have hBoundsM (θ z : ℝ) (hz : |z|≤r) : ‖sheetSecond F (movingBarrierBottomInput l θ z)‖≤M := by
    rw [h2B]
    exact hNearM θ z hz
  have hErr₂ (θ z : ℝ) (hz : |z|≤r) :
      ‖sheetSecond F (movingBarrierBottomInput l θ z)-sheetSecond ref (movingBarrierBottomInput l θ z)‖≤e := by
    rw [h2B]
    exact hNear₂ θ z hz
  have hErr₀ (z θ y : ℝ) (hz : |z|≤1/2) (hy : y∈Icc 0 highTop) :
      let p := barrierUnshift (movingBarrierGraph l) (z,θ,y)
      ‖F p-ref p‖≤e := by
    dsimp only
    rw [(hGerm z θ y hy).eq_of_nhds]
    exact hNear₀ z θ y hz hy
  have hErr₁ (z θ y : ℝ) (hz : |z|≤1/2) (hy : y∈Icc 0 highTop) :
      let p := barrierUnshift (movingBarrierGraph l) (z,θ,y)
      ‖fderiv ℝ F p-fderiv ℝ ref p‖≤e := by
    dsimp only
    rw [(hGerm z θ y hy).fderiv_eq]
    exact hNear₁ z θ y hz hy
  obtain ⟨⟨q,hq,hqB⟩,hBand⟩ := hRobust x.2.2.2.2.re hAxis hSmooth₂ hl hSlope' he hℓ hℓ₁ hℓ₂
    hBoundsB hBoundsM hErr₂ hErr₀ hErr₁
  have hSame (z θ y : ℝ) (hy : y∈Icc 0 highTop) :
      shiftedFeedbackHeight F (movingBarrierGraph l) z θ y =
        shiftedFeedbackHeight G (movingBarrierGraph l) z θ y :=
    Y.normalizedBarrierMap_shifted_band_height_transfer (k:=k) (δ:=δ) (ε:=ε) (η:=η)
      b hs hd hReal hRoom L S.graph S.smooth.continuous hℓ hWidth z θ y hy
  refine ⟨⟨q,hq,fun z θ hz => ?_⟩,fun z θ y hz hy => ?_⟩
  · rw [← hSame z θ 0 h0H]
    exact hqB z θ hz
  · rw [← hSame z θ y hy]
    exact hBand z θ y hz hy

set_option maxHeartbeats 1900000 in
/-- Critical trapping for the original normalized physical map at
the continued circle parameters. A single choice of edge radius
and error threshold works for the stated uniform budgets. The
proof only uses the smooth extension on the unchanged shifted band. -/
theorem actual_normalized_critical_trapping
    {k : ℕ} {δ ε η ρ w τ : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hdb : D < b.rIn)
    (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    (L : PhysicalSheetInput→LiftState)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
    (hUnit : ∀ θ, HasDerivAt
      (fun y : ℝ => (Y.normalizedBarrierMap hs hd hRoom L S.graph (0,θ,y)).2.2) 1 0)
    (param : GoodParameters ε η ρ) {Dr B M c K : ℝ}
    (hεD : ε*Dr<1) (hB : 0 ≤ B) (hM : 0 ≤ M) (hc : 0 ≤ c) (hKb : 0 ≤ K)
    (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤Dr) :
    ∃ r e₀ : ℝ, 0<r ∧ r≤1/6 ∧ 0<e₀ ∧
      let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
      let ref := referenceRealLift k δ x.2.2.2.2.re ε η 0
      ∀ {l : ℝ→ℝ}, ContDiff ℝ 2 l →
        (∀ θ, movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ) →
      ∀ {e : ℝ}, e∈Icc 0 e₀ →
        D+Real.exp D*(highTop+K*e)<b.rIn →
        (∀ θ, |l θ|≤K*e) → (∀ θ, |deriv l θ|≤K*e) → (∀ θ, |deriv (deriv l) θ|≤c) →
        (∀ θ z, |z|≤r → ‖fderiv ℝ G (movingBarrierBottomInput l θ z)‖≤B) →
        (∀ θ z, |z|≤r → ‖sheetSecond G (movingBarrierBottomInput l θ z)‖≤M) →
        (∀ θ z, |z|≤r → let p := movingBarrierBottomInput l θ z
          ‖sheetSecond G p-sheetSecond ref p‖≤e) →
        (∀ z θ y, |z|≤1/2 → y∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (z,θ,y)
          ‖G p-ref p‖≤e) →
        (∀ z θ y, |z|≤1/2 → y∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (z,θ,y)
          ‖fderiv ℝ G p-fderiv ℝ ref p‖≤e) →
        (∃ q : ℝ, 0<q ∧ ∀ z θ, |z|≤1/2 → q*z^2≤ shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0) ∧
        ∀ z θ y, |z|≤1/2 → y∈Icc 0 highTop →
          shiftedFeedbackHeight G (movingBarrierGraph l) z θ y∈Ico 0 highTop ∧
          (shiftedFeedbackHeight G (movingBarrierGraph l) z θ y=0 ↔ z=0 ∧ y=0) := by
  obtain ⟨r,e₀,hr,hr₁,he₀,h⟩ := actual_normalized_critical_trapping_uniform (k:=k) (δ:=δ)
    param hεD hB hM hc hKb hD
  exact ⟨r,e₀,hr,hr₁,he₀,h b Y hs hd hReal hRoom hdb hSmall L S hF hS hK hUnit⟩

#print axioms actual_normalized_critical_trapping
#print axioms actual_normalized_critical_trapping_uniform

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
