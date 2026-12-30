import NT.DynamicalSystems.BasinCrisis.StableGraphBasin

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

def PrecriticalStablePlaqueFor {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (D : RealizedBandCenterLaw L F 0 highTop hIn) (δ ε η : ℝ) : Prop :=
  ∃ (Γ : HistoryCharts UpperBandState)
    (K : Set PlaqueInterval) (R B : ℝ),
    let G := bandDynamics F 0 highTop hIn
    let gamma := min (δ^2/16) (ε^2*η)/8
    Γ∈chartWrapSet (bandHorizontal 0 highTop) ∧
    (∀ i, Γ∈chartGoodAt G D.backward_expansion i) ∧
    (∀ i, Γ∈D.source.tail i) ∧
    0 < gamma ∧ IsCompact K ∧ 0 < (unitPlaqueLength : Measure PlaqueInterval) K ∧
    0<R ∧ 1≤B ∧
    ∀ t : PlaqueInterval, t∈K → t.val∈Ioo (0:ℝ) 1 ∧ ((Γ 0).1 t)∈forwardBasin G D.law ∧
      ((Γ 0).1 t)∈(D.law : Measure UpperBandState).support ∧
      ∀ (p : LiftState), liftProjection p=((Γ 0).1 t).val →
        HasLiftedStableGraphAt L p (gamma/2) R B
          (liftProjection ⁻¹' forwardBasin F (D.law.map measurable_subtype_coe.aemeasurable))

def HasPrecriticalStablePlaque (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (δ ε η : ℝ) : Prop :=
  ∃ D : RealizedBandCenterLaw L F 0 highTop hIn, PrecriticalStablePlaqueFor D δ ε η

set_option maxHeartbeats 1400000 in
/-- The actual nearby coupled lift admits nonlinear, exponentially
tracking Lipschitz graphs through every point of a compact generic
subset of a complete chart. The upper-band trapping hypothesis is
the same one used to obtain the ergodic center law. -/
theorem concrete_precritical_stable_plaque_for_source
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, 321≤k₀ ∧ ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ Q : CenterChartSource L 0 highTop→Prop,
            UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) Q →
            ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
              Q D.source ∧ D.HasNegativeCenterRate δ ε η ∧ PrecriticalStablePlaqueFor D δ ε η := by
  obtain ⟨k₁,h321,h₁⟩ := concrete_precritical_tempered_plaque_neighborhood_for_source (ν:=ν) hδ hδ' P hεB hB₀
  obtain ⟨k₂,B,hB,h₂⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₁ k₂,h321.trans (le_max_left _ _),fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,hNear₁⟩ := h₁ k ((le_max_left _ _).trans hk)
  obtain ⟨hRoom,H,hUniform⟩ := h₂ k ((le_max_right _ _).trans hk)
  let r := min r₁ 1
  have hr : 0 < r := lt_min hr₁ zero_lt_one
  refine ⟨r,hr,fun μ hμ hρ L F hL hF hDeck hLift hIn hNear Q hSup => ?_⟩
  let G := bandDynamics F 0 highTop hIn
  let gamma := min (δ^2/16) (ε^2*η)/8
  let delay := gamma/4
  have hGamma : 0 < gamma := by
    have := P.positive_step
    have := P.positive_forcing
    dsimp [gamma]
    positivity
  have hDelay : 0 < delay := by dsimp [delay]; positivity
  have hJet : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r₁ :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  obtain ⟨D,hSeed,hRate,Γ,K,C,hW,hH,hTail,hG,hC,hKC,hKm,hK⟩ :=
    hNear₁ μ hμ hρ L F hL hF hDeck hLift hIn hJet Q hSup delay hDelay
  let Λ := 4*(k:ℝ)
  have hΛ : 1 < Λ := by dsimp [Λ]; linarith only [hRoom,hB]
  have hBlock := hUniform L hr.le (min_le_right _ _)
    (fun p hp => by rw [←reference_lift_height_first_eq k δ ν ε η μ 0]; exact hNear.first_error p hp)
    (fun p hp => by rw [←reference_lift_height_second_eq k δ ν ε η μ 0]; exact hNear.second_error p hp)
  have hCone (p : LiftState) (hp : p.2.2∈Icc 0 highTop) (v : CenterVector) (hv : ‖v‖≤1) :
      Λ≤(fderiv ℝ L p (1,v)).1 ∧ ‖(fderiv ℝ L p (1,v)).2‖≤(fderiv ℝ L p (1,v)).1/4 := by
    refine ⟨hBlock.1.expansion p hp v hv,?_⟩
    let A := fderiv ℝ L p
    have Hc : ‖derivativeBlockC A‖ ≤ B := (hBlock.2.2 p hp).2.2.1
    have Hd : ‖derivativeBlockD A‖ ≤ B := (hBlock.2.2 p hp).2.2.2
    have hv' : ‖derivativeBlockD A v‖ ≤ B := by
      have hbv := mul_le_mul_of_nonneg_left hv (zero_le_one.trans hB)
      rw [mul_one] at hbv
      exact ((derivativeBlockD A).le_opNorm v).trans
        ((mul_le_mul_of_nonneg_right Hd (norm_nonneg v)).trans hbv)
    have hh : ‖(A (1,v)).2‖≤2*B := by
      rw [derivative_block_decompose]
      change ‖(1:ℝ) • derivativeBlockC A+derivativeBlockD A v‖ ≤ _
      rw [one_smul]
      exact (norm_add_le _ _).trans (by linarith only [Hc,hv'])
    have hExp := hBlock.1.expansion p hp v hv
    change Λ≤(fderiv ℝ L p (1,v)).1 at hExp
    change 8*(B+1)≤Λ at hRoom
    exact hh.trans (by linarith only [hRoom,hExp])
  obtain ⟨HH,hHH,hTaylor⟩ := uniform_lift_taylor_pair L hL hDeck 0 highTop
  let kappa := gamma/2
  let KErr := rescaledTaylorConstant HH C kappa delay
  have hKErr : 0≤KErr := by dsimp [KErr,rescaledTaylorConstant]; positivity
  have hKappa : 0<kappa := half_pos hGamma
  have hDelayK : delay≤kappa := by change gamma/4≤gamma/2; linarith only [hGamma]
  have hKappaBeta : kappa<gamma := half_lt_self hGamma
  obtain ⟨R,e,hR,hR',he,hRE,hE₁,hE₂⟩ := stable_box_radius hΛ hKappaBeta hKErr
  refine ⟨D,hSeed,hRate,Γ,K,R,max 1 C,hW,hH,hTail,hGamma,hKC,hKm,hR,le_max_left _ _,fun t ht => ?_⟩
  obtain ⟨ht',hGen,hSup,hShift⟩ := hK t ht
  refine ⟨ht',hGen,hSup,fun p hp => ?_⟩
  let x := (Γ 0).1 t
  have hp' : p.2.2∈Icc 0 highTop := by
    have hh := x.property
    rw [←hp] at hh
    exact hh
  have hx : (⟨liftProjection p,hp'⟩ : UpperBandState)=x := Subtype.ext hp
  obtain ⟨S⟩ := D.lifted_orbit_splitting hLift hΛ hCone p hp'
  have hProj : Semiconj (Subtype.val : UpperBandState→State) G F := fun _ => rfl
  have hOrbits (j : ℕ) : ((G^[j]) x).val=liftProjection ((L^[j]) p) := by
    rw [hProj.iterate_right,hLift.iterate_right,hp]
  have hBand (j : ℕ) : ((L^[j]) p).2.2∈Icc 0 highTop := by
    have h := ((G^[j]) x).property
    rw [hOrbits j] at h
    exact h
  obtain ⟨N,_,hN,hStable⟩ := D.adapted_norm_of_shifted_lift x hC.le hGamma
    (le_refl gamma) hShift
  change LiftedOrbitSplitting L p (fun j => D.field ((G^[j]) ⟨liftProjection p,hp'⟩)) Λ at S
  rw [hx] at S
  have hErr := liftedRescaledError_bound_with hHH hTaylor hBand S N hDelay.le hDelayK hN
  have hg := lifted_stable_graph_at_of_splitting hΛ S N hDelay.le hDelayK hR hR'
    he.le hRE hE₁ hE₂ hKErr hN hStable hErr
  have hGen' : (⟨liftProjection p,hp'⟩ : UpperBandState)∈forwardBasin G D.law := hx.symm ▸ hGen
  exact hg.in_physical_basin hLift hp' hGen' hKappa hR.le

theorem concrete_precritical_stable_plaque_from_seed
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ (seed : CenterVector), seed.2∈Icc 0 highTop →
            ∀ W : SeedInterval, ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
              D.source=CenterChartSource.horizontal L 0 highTop seed W ∧ PrecriticalStablePlaqueFor D δ ε η := by
  obtain ⟨k₀,h321,h⟩ := concrete_precritical_stable_plaque_for_source (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨min r δ,lt_min hr hδ,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear seed hseed W => ?_⟩
  have hJet : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  obtain ⟨D,hS,_,hRest⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hJet _
    (horizontal_upperBand_source_supply (by omega : 2≤k) hδ.le hδ' ν ε η μ hL hF hLift hIn
      (fun p hp => (hNear.first_error p hp).trans (min_le_right _ _)) seed hseed W)
  exact ⟨D,hS,hRest⟩

theorem concrete_precritical_stable_plaque
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          HasPrecriticalStablePlaque L F hIn δ ε η := by
  obtain ⟨k₀,h⟩ := concrete_precritical_stable_plaque_from_seed (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨r,hr,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear => ?_⟩
  obtain ⟨D,_,hD⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hNear (0,0) (by norm_num) SeedInterval.unit
  exact ⟨D,hD⟩

#print axioms concrete_precritical_stable_plaque_for_source
#print axioms concrete_precritical_stable_plaque_from_seed
#print axioms concrete_precritical_stable_plaque

end
end BasinCrisis
