import NT.DynamicalSystems.BasinCrisis.LocalPlaqueLift
import NT.DynamicalSystems.BasinCrisis.EnlargedUpperCone

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The volume argument uses the stable graph target only through
its measurability and the slice intersections. -/
theorem physical_volume_pos_of_local_stable_graphs
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {E : Set State} (hMeas : MeasurableSet E)
    (Γ : HistoryCharts UpperBandState) (K : Set PlaqueInterval)
    (hW : Γ∈chartWrapSet (bandHorizontal 0 highTop))
    (hKC : IsCompact K) (hKm : 0<(unitPlaqueLength : Measure PlaqueInterval) K)
    {kappa R b : ℝ} (hκ : 0<kappa) (hR : 0<R) (hb : 1≤b)
    (hGraph : ∀ t∈K, ∀ p : LiftState, liftProjection p=((Γ 0).1 t).val →
      HasLiftedStableGraphAt L p kappa R b (liftProjection ⁻¹' E))
    {σ Λ A B H M : ℝ} (hσ : 0<σ) (hM : 1≤M)
    (hCone : HorizontalConeJetBounds L (liftHeightBand (-σ) (highTop+σ)) Λ A B H)
    (hRoom : 2*(A+B)≤Λ)
    (hDer : ∀ q∈liftHeightBand (-σ) (highTop+σ), ‖fderiv ℝ L q‖≤M) :
    0 < (volume : Measure State) E := by
  have hb₀ : 0≤b := zero_le_one.trans hb
  let r := min (1/4) (min (R/(2*b+1)) (min (1/(16*b+1)) (σ/(4*b+1))))
  have hD₂ : 0<2*b+1 := by positivity
  have hD₁₆ : 0<16*b+1 := by positivity
  have hD₄ : 0<4*b+1 := by positivity
  have hr : 0<r := lt_min (by norm_num) (lt_min (div_pos hR hD₂)
    (lt_min (div_pos zero_lt_one hD₁₆) (div_pos hσ hD₄)))
  have hr₁ : r≤1/4 := min_le_left _ _
  have hrR : b*(2*r)≤R := by
    have h : r≤R/(2*b+1) := (min_le_right _ _).trans (min_le_left _ _)
    have hh := (le_div_iff₀ hD₂).mp h
    nlinarith only [hh,hr]
  have hrW : 16*b*r≤1 := by
    have h : r≤1/(16*b+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh := (le_div_iff₀ hD₁₆).mp h
    nlinarith only [hh,hr]
  have hrσ : 4*b*r≤σ := by
    have h : r≤σ/(4*b+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ hD₄).mp h
    nlinarith only [hh,hr]
  obtain ⟨t,v,z₀,ht,hLocal,hCenter,hShape⟩ :=
    complete_plaque_local_lift Γ hW hKC hKm hr (by linarith only [hr₁])
  have hLip : LipschitzWith 1 liftProjection := LipschitzWith.of_dist_le_mul (fun a b => by
    simpa using liftProjection_dist_le a b)
  apply physical_volume_pos_of_lift hMeas
  refine lifted_volume_of_stable_graph_slices hL (liftHeightBand_convex _ _) hCone hRoom hM hDer
    (W:=1) zero_lt_one hb hκ hr hrR hrW _ (hMeas.preimage hLip.continuous.measurable)
    t ht v z₀ (fun x hx y hy hxy => (hShape x hx y hy hxy).2)
    (fun x hx y hy hxy => ((hShape x hx y hy hxy).1).trans (by linarith only [hr₁]))
    hCenter ?_ ?_
  · intro x hx
    obtain ⟨s,hs,_,hp⟩ := hLocal x hx
    exact hGraph s hs _ hp
  · intro x hx j y hy
    obtain ⟨s,hs,_,hProj⟩ := hLocal x hx
    let G := bandDynamics F 0 highTop hIn
    let p := (x,v x)
    let q := (L^[j]) p
    have hSem : Semiconj (Subtype.val : UpperBandState→State) G F := fun _ => rfl
    have hEq : liftProjection q=((G^[j]) ((Γ 0).1 s)).val := by
      dsimp [q,p]
      rw [hLift.iterate_right,hSem.iterate_right,hProj]
    have hq := ((G^[j]) ((Γ 0).1 s)).property
    rw [←hEq] at hq
    change q.2.2∈Icc (0:ℝ) highTop at hq
    have hY : ‖y-q‖≤σ := hy.trans hrσ
    have hZ : |y.2.2-q.2.2|≤σ := (norm_snd_le (y-q).2).trans ((norm_snd_le (y-q)).trans hY)
    change y.2.2∈Icc (-σ) (highTop+σ)
    exact ⟨by linarith only [(abs_le.mp hZ).1,hq.1],by linarith only [(abs_le.mp hZ).2,hq.2]⟩

theorem physical_basin_pos_of_local_stable_plaque_for
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η : ℝ} (D : RealizedBandCenterLaw L F 0 highTop hIn)
    (hStable : PrecriticalStablePlaqueFor D δ ε η)
    {σ Λ A B H M : ℝ} (hσ : 0<σ) (hM : 1≤M)
    (hCone : HorizontalConeJetBounds L (liftHeightBand (-σ) (highTop+σ)) Λ A B H)
    (hRoom : 2*(A+B)≤Λ)
    (hDer : ∀ q∈liftHeightBand (-σ) (highTop+σ), ‖fderiv ℝ L q‖≤M) :
    0 < (volume : Measure State)
      (forwardBasin F (D.law.map measurable_subtype_coe.aemeasurable)) := by
  obtain ⟨Γ,K,R,b,hW,_,_,hGamma,hKC,hKm,hR,hb,hGraph⟩ := hStable
  exact physical_volume_pos_of_local_stable_graphs (hIn:=hIn) hL hLift
    (forwardBasin_measurable_of_continuous hF _) Γ K hW hKC hKm
    (half_pos hGamma) hR hb (fun t ht => (hGraph t ht).2.2.2) hσ hM hCone hRoom hDer

theorem physical_basin_pos_of_local_stable_plaque
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η : ℝ} (hStable : HasPrecriticalStablePlaque L F hIn δ ε η)
    {σ Λ A B H M : ℝ} (hσ : 0<σ) (hM : 1≤M)
    (hCone : HorizontalConeJetBounds L (liftHeightBand (-σ) (highTop+σ)) Λ A B H)
    (hRoom : 2*(A+B)≤Λ)
    (hDer : ∀ q∈liftHeightBand (-σ) (highTop+σ), ‖fderiv ℝ L q‖≤M) :
    ∃ m : ProbabilityMeasure State, Ergodic F (m : Measure State) ∧
      0 < (volume : Measure State) (forwardBasin F m) := by
  obtain ⟨D,hD⟩ := hStable
  exact ⟨D.law.map measurable_subtype_coe.aemeasurable, D.physical_law_ergodic hF.measurable,
    physical_basin_pos_of_local_stable_plaque_for hL hF hLift D hD hσ hM hCone hRoom hDer⟩

def HasAmbientUpperCone (L : LiftState→LiftState) : Prop :=
  ∃ σ Λ A B H M : ℝ, 0<σ ∧ 1≤M ∧
    HorizontalConeJetBounds L (liftHeightBand (-σ) (highTop+σ)) Λ A B H ∧
    2*(A+B)≤Λ ∧ 1<Λ-A ∧ ∀ q∈liftHeightBand (-σ) (highTop+σ), ‖fderiv ℝ L q‖≤M

/-- A positive-physical-volume basin for an ergodic law exists
throughout a sufficiently small concrete precritical
neighborhood, uniformly in the height parameter, conditional
on invariance of the upper band. This does not claim full
relative volume or a common basin for different parameters. -/
theorem concrete_precritical_pos_physical_basin_for_source
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀<1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, 321≤k₀ ∧ ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ Q : CenterChartSource L 0 highTop→Prop,
            UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) Q →
            ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
              Q D.source ∧ D.HasNegativeCenterRate δ ε η ∧ PrecriticalStablePlaqueFor D δ ε η ∧ HasAmbientUpperCone L ∧
              0 < (volume : Measure State)
                (forwardBasin F (D.law.map measurable_subtype_coe.aemeasurable)) := by
  obtain ⟨k₁,h321,h₁⟩ := concrete_precritical_stable_plaque_for_source (ν:=ν) hδ hδ' P hεB hB₀
  obtain ⟨k₂,B,hB,h₂⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₁ k₂,h321.trans (le_max_left _ _),fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,hn⟩ := h₁ k ((le_max_left _ _).trans hk)
  obtain ⟨hRoom,H,hUniform⟩ := h₂ k ((le_max_right _ _).trans hk)
  let r := min r₁ 1
  have hr : 0<r := lt_min hr₁ zero_lt_one
  refine ⟨r,hr,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear Q hSup => ?_⟩
  have hJet : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r₁ :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  obtain ⟨D,hSeed,hRate,hStable⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hJet Q hSup
  have hBlock := hUniform L hr.le (min_le_right _ _)
    (fun p hp => by rw [←reference_lift_height_first_eq k δ ν ε η μ 0]; exact hNear.first_error p hp)
    (fun p hp => by rw [←reference_lift_height_second_eq k δ ν ε η μ 0]; exact hNear.second_error p hp)
  have hC (q : LiftState) (hq : q∈liftHeightBand 0 highTop) : ‖(fderiv ℝ L q (1,0)).2‖≤B :=
    (hBlock.2.2 q hq).2.2.1
  obtain ⟨σ,M,H',hσ,hM,hCone,hRoom',hDer⟩ :=
    enlarged_upper_cone L hL hDeck hBlock.1 (min_le_right _ _) hB hRoom hC
  have hExpand : 1<(4*(k:ℝ)-1)-(r+1) := by
    linarith only [hRoom,hB,(show r≤1 from min_le_right _ _)]
  exact ⟨D,hSeed,hRate,hStable,⟨σ,_,_,_,H',M,hσ,hM,hCone,hRoom',hExpand,hDer⟩,
    physical_basin_pos_of_local_stable_plaque_for
    hL hF hLift D hStable hσ hM hCone hRoom' hDer⟩

theorem concrete_precritical_pos_physical_basin_from_seed
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀<1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ (seed : CenterVector), seed.2∈Icc 0 highTop →
            ∀ W : SeedInterval, ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
              D.source=CenterChartSource.horizontal L 0 highTop seed W ∧ PrecriticalStablePlaqueFor D δ ε η ∧
              0 < (volume : Measure State)
                (forwardBasin F (D.law.map measurable_subtype_coe.aemeasurable)) := by
  obtain ⟨k₀,h321,h⟩ := concrete_precritical_pos_physical_basin_for_source (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨min r δ,lt_min hr hδ,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear seed hs W => ?_⟩
  have hJet : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  obtain ⟨D,hS,_,hRest,_,hVol⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hJet _
    (horizontal_upperBand_source_supply (by omega : 2≤k) hδ.le hδ' ν ε η μ hL hF hLift hIn
      (fun p hp => (hNear.first_error p hp).trans (min_le_right _ _)) seed hs W)
  exact ⟨D,hS,hRest,hVol⟩

theorem concrete_precritical_pos_physical_basin
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀<1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∃ m : ProbabilityMeasure State, Ergodic F (m : Measure State) ∧
            0 < (volume : Measure State) (forwardBasin F m) := by
  obtain ⟨k₀,h⟩ := concrete_precritical_pos_physical_basin_from_seed (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨r,hr,fun μ hμ hρ L F hL hF hDeck hLift hIn hNear => ?_⟩
  obtain ⟨D,_,_,hVol⟩ := hn μ hμ hρ L F hL hF hDeck hLift hIn hNear (0,0) (by norm_num) SeedInterval.unit
  exact ⟨D.law.map measurable_subtype_coe.aemeasurable,D.physical_law_ergodic hF.measurable,hVol⟩

#print axioms physical_volume_pos_of_local_stable_graphs
#print axioms physical_basin_pos_of_local_stable_plaque_for
#print axioms concrete_precritical_pos_physical_basin_for_source
#print axioms concrete_precritical_pos_physical_basin_from_seed
#print axioms physical_basin_pos_of_local_stable_plaque
#print axioms concrete_precritical_pos_physical_basin

end
end BasinCrisis
