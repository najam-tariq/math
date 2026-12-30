import NT.DynamicalSystems.BasinCrisis.SaddleSeededPhysicalLaw
import NT.DynamicalSystems.BasinCrisis.UnstableErgodicPlaqueLaw
import NT.DynamicalSystems.BasinCrisis.ConePlaqueBasinTransport

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

def CenterChartSource.unstable (L : LiftState→LiftState) (lo hi : ℝ)
    (p : LiftState) {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ) : CenterChartSource L lo hi :=
  ⟨fun i => unstableForwardTailCharts L p g i,fun _ => isClosed_closure⟩

/-- The chart source identifies the very same actual unstable graph,
including a backward orbit on it through every local graph point. -/
def UnstableCenterChartSourceAt (L : LiftState→LiftState) (lo hi : ℝ)
    (p : LiftState) (j : ℤ) (Q : CenterChartSource L lo hi) : Prop :=
  ∃ (r ρ : ℝ) (_ : 0<r) (_ : 0<ρ) (g : LocalLiftGraphSpace p r ρ),
    Q=CenterChartSource.unstable L lo hi p g ∧ LocalSaddleTransformFor L p j g ∧
    (∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi) ∧
    (∀ x : LocalGraphBase r, x.val=0 → liftGraphPoint p g x=p) ∧
    ∀ x : LocalGraphBase r, ∃ b : ℕ→LocalGraphBase r, b 0=x ∧
      (∀ n, L (liftGraphPoint p g (b (n+1)))=liftGraphPoint p g (b n)+deckTranslation j 0) ∧
      Tendsto (fun n => liftGraphPoint p g (b n)) atTop (𝓝 p)

set_option maxHeartbeats 1200000 in
theorem unstable_upperBand_source_supply
    {k : ℕ} (hk : 2≤k) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    (ν ε η μ : ℝ) {L : LiftState→LiftState} {F : State→State}
    (hL : ContDiff ℝ 2 L) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (hNear : ∀ q : LiftState, q.2.2∈Icc 0 highTop →
      ‖fderiv ℝ L q-fderiv ℝ (referenceRealLift k δ ν ε η μ) q‖≤δ)
    (hDeck : ∀ d q, L (q+deckTranslation d 0)=L q+deckTranslation ((4*(k:ℤ)+1)*d) 0)
    {p : LiftState} (hp : p.2.2∈Icc 0 highTop)
    (hSeed : HasWeakUnstableSeedRecords L F hL.continuous hF p (k:ℤ)) :
    UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1))
      (UnstableCenterChartSourceAt L 0 highTop p (k:ℤ)) := by
  intro A B H D hA hHorizontal
  let S := 4*δ/(4*(k:ℝ)-1)
  let R := chartAngleBound 0 highTop S
  have hKeep (W : SeedInterval) := coupled_chart_angle_property k hk hδ hδ' ν ε η μ
    L hL F hLift 0 highTop hIn D hNear p.2 hp W
  obtain ⟨r,ρ,hr,hρ,g,_,hBand,Ξ,_,_,hTransform,hAnch,hBack,_,_,hInv,hLo,hHi,hW,hPast,hAng,hTail⟩ :=
    unstable_invariant_joint_plaque_law hL hF hLift hDeck 0 highTop hIn D hA hHorizontal
      hp hSeed R (chartAngleBound_closed _ _ _) (fun n => clipHistoryCharts_carries_angle _ _ _ n) hKeep
  obtain ⟨ζ,hHist,hPresent,hL',hH',hWrap,hPast',hAng',hTail'⟩ :=
    unstable_ergodic_component_with_arc_tails hF 0 highTop hIn hp g D.expander Ξ hInv hW hPast R hAng
      hTail hLo hHi
  exact ⟨ζ,CenterChartSource.unstable L 0 highTop p g,⟨r,ρ,hr,hρ,g,rfl,hTransform,hBand,hAnch,hBack⟩,
    hHist,hPresent,hL',hH',hWrap,hPast',hAng',hTail'⟩

theorem physical_supported_basin_pos_of_local_stable_plaque_for
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η : ℝ} (D : RealizedBandCenterLaw L F 0 highTop hIn)
    (hStable : SupportedStablePlaqueFor D δ ε η) (hCone : HasAmbientUpperCone L) :
    0 < (volume : Measure State)
      (supportedForwardBasin F (D.law.map measurable_subtype_coe.aemeasurable)) := by
  obtain ⟨Γ,K,R,b,hW,_,_,hGamma,hKC,hKm,hR,hb,hGraph⟩ := hStable
  obtain ⟨σ,Λ,A,B,H,M,hσ,hM,hJet,hRoom,_,hDer⟩ := hCone
  exact physical_volume_pos_of_local_stable_graphs (hIn:=hIn) hL hLift
    (supportedForwardBasin_measurable hF _) Γ K hW hKC hKm
    (half_pos hGamma) hR hb (fun t ht => (hGraph t ht).2) hσ hM hJet hRoom hDer

/-- The nearby-plaque length comparison for one specific stable plaque
of the chosen law. The base lift is tied to the same complete chart
and its forward-arc tails. -/
def StableConeCaptureFor {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (D : RealizedBandCenterLaw L F 0 highTop hIn) : Prop :=
  ∃ (Γ : HistoryCharts UpperBandState) (K : Set PlaqueInterval) (t : Set ℝ) (v : ℝ→CenterVector) (a c : ℝ),
    IsCompact K ∧ 0<a ∧ a≤1/16 ∧ 1≤c ∧ 0<(volume : Measure ℝ) t ∧
    (∀ i, Γ∈D.source.tail i) ∧
    (∀ x∈t, ∃ s∈K, (s : PlaqueInterval).val=x ∧ liftProjection (x,v x)=((Γ 0).1 s).val) ∧
    (∀ x∈t, Icc (x-4*a) (x+4*a)⊆Ioo (0:ℝ) 1) ∧
    (∀ x∈t, ∀ y∈t, x<y → y-x≤2*a ∧ ‖v y-v x‖≤y-x) ∧
    ∀ (l u : ℝ) (z : ℝ→CenterVector), LipschitzOnWith 1 z (Icc l u) →
      (∀ x∈t, Icc (x-a) (x+a)⊆Icc l u) →
      (∀ x∈t, ‖z x-v x‖≤a/2) →
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc l u ∧
        (∀ x∈U, liftProjection (x,z x)∈supportedForwardBasin F (D.law.map measurable_subtype_coe.aemeasurable)) ∧
        (volume : Measure ℝ) t≤ENNReal.ofReal c*volume U

set_option maxHeartbeats 1600000 in
theorem SupportedStablePlaqueFor.captures_nearby_cones
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η : ℝ} {D : RealizedBandCenterLaw L F 0 highTop hIn}
    (hStable : SupportedStablePlaqueFor D δ ε η) (hCone : HasAmbientUpperCone L) :
    StableConeCaptureFor D := by
  obtain ⟨Γ,K,R,b,hWrap,_,hTail,hGamma,hKC,hKm,hR,hb,hGraph⟩ := hStable
  obtain ⟨σ,Λ,A,B,H,M,hσ,hM,hJet,hRoom,hExpand,hDer⟩ := hCone
  let κ := (min (δ^2/16) (ε^2*η)/8)/2
  have hκ : 0<κ := half_pos hGamma
  have hNon : K.Nonempty := nonempty_of_measure_ne_zero hKm.ne'
  obtain ⟨sL,hsL,hMin⟩ := hKC.exists_isMinOn hNon
    (continuous_subtype_val : Continuous (Subtype.val : PlaqueInterval→ℝ)).continuousOn
  obtain ⟨sU,hsU,hMax⟩ := hKC.exists_isMaxOn hNon
    (continuous_subtype_val : Continuous (Subtype.val : PlaqueInterval→ℝ)).continuousOn
  have hlo : 0<sL.val := (hGraph sL hsL).1.1
  have hup : sU.val<1 := (hGraph sU hsU).1.2
  let a₀ := min (1/16) (min (R/(2*b)) (min (1/(16*b)) (σ/(4*b))))
  let eta := min (sL.val/8) ((1-sU.val)/8)
  let a := min a₀ eta
  have hb' : 0<b := zero_lt_one.trans_le hb
  have ha₁ : 0<a₀ := lt_min (by norm_num) (lt_min (div_pos hR (by positivity))
    (lt_min (div_pos zero_lt_one (by positivity)) (div_pos hσ (by positivity))))
  have ha : 0<a := lt_min ha₁ (lt_min (by positivity) (div_pos (sub_pos.mpr hup) (by norm_num)))
  have haLe : a≤a₀ := min_le_left _ _
  have ha₀ : a≤1/4 := (haLe.trans (min_le_left _ _)).trans (by norm_num)
  have haR : b*(2*a)≤R := by
    have h := (le_div_iff₀ (show 0<2*b by positivity)).mp
      (show a≤R/(2*b) from haLe.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h]
  have haW : (16*b*a)≤1 := by
    have h := (le_div_iff₀ (show 0<16*b by positivity)).mp
      (show a≤1/(16*b) from haLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith only [h]
  have haσ : 4*b*a≤σ := by
    have h := (le_div_iff₀ (show 0<4*b by positivity)).mp
      (show a≤σ/(4*b) from haLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [h]
  obtain ⟨t,v,_,ht,hLocal,_,hShape⟩ :=
    complete_plaque_local_lift Γ hWrap hKC hKm ha (by linarith only [ha₀])
  let m : ProbabilityMeasure State := D.law.map measurable_subtype_coe.aemeasurable
  let E := liftProjection ⁻¹' supportedForwardBasin F m
  have hE : MeasurableSet E :=
    (supportedForwardBasin_measurable hF m).preimage continuous_projection_of_lift.measurable
  have hGraphs (x : ℝ) (hx : x∈t) : HasLiftedStableGraphAt L (x,v x) κ R b E := by
    obtain ⟨s,hs,_,hp⟩ := hLocal x hx
    exact (hGraph s hs).2 _ hp
  have hTube (x : ℝ) (hx : x∈t) (n : ℕ) (y : LiftState) (hy : ‖y-(L^[n]) (x,v x)‖≤4*b*a) :
      y∈liftHeightBand (-σ) (highTop+σ) := by
    obtain ⟨s,_,_,hp⟩ := hLocal x hx
    let q := (L^[n]) (x,v x)
    have hP : liftProjection (x,v x)∈physicalWindow 0 highTop := hp ▸ ((Γ 0).1 s).property
    have hQ : liftProjection q∈physicalWindow 0 highTop := by
      dsimp [q]
      rw [hLift.iterate_right]
      exact (hIn.iterate n) hP
    have hZ : |y.2.2-q.2.2|≤σ :=
      (norm_snd_le (y-q).2).trans ((norm_snd_le (y-q)).trans (hy.trans haσ))
    change q.2.2∈Icc (0:ℝ) highTop at hQ
    exact ⟨by linarith only [(abs_le.mp hZ).1,hQ.1],by linarith only [(abs_le.mp hZ).2,hQ.2]⟩
  obtain ⟨c,hc,hCapture⟩ := tracked_stable_piece_transports_to_cone hL (liftHeightBand_convex _ _)
    hJet hRoom hExpand hM hDer (W:=1) zero_lt_one hκ hb ha haR haW t v E hE
    (fun x hx y hy hxy => (hShape x hx y hy hxy).2)
    (fun x hx y hy hxy => (hShape x hx y hy hxy).1.trans (by linarith only [ha₀]))
    hGraphs hTube
  have hMargin (x : ℝ) (hx : x∈t) : Icc (x-4*a) (x+4*a)⊆Ioo (0:ℝ) 1 := by
    obtain ⟨s,hs,he,_⟩ := hLocal x hx
    have hL : sL.val≤x := he ▸ hMin hs
    have hR' : x ≤ sU.val := he ▸ (show s.val ≤ sU.val from hMax hs)
    have hηL : a ≤ sL.val/8 := (min_le_right _ _).trans (min_le_left _ _)
    have hηR : a ≤ (1-sU.val)/8 := (min_le_right _ _).trans (min_le_right _ _)
    intro y hy
    exact ⟨by linarith only [hy.1,hL,hηL,hlo], by linarith only [hy.2,hR',hηR,hup]⟩
  exact ⟨Γ,K,t,v,a,c,hKC,ha,haLe.trans (min_le_left _ _),hc,ht,hTail,hLocal,hMargin,hShape,hCapture⟩

set_option maxHeartbeats 1250000 in
/-- A single selected law has the actual unstable arc tails, a negative
center rate, stable graphs in its supported basin, and positive physical
basin volume. The other plaques are shown to approach the same saddle;
a uniform supported-basin fraction on them is a separate step. -/
theorem concrete_precritical_unstable_physical_law
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ p : LiftState, p.1∈Ioo (0:ℝ) 1 ∧ p.2.2∈Ioo 0 highTop ∧
          L p=p+deckTranslation (k:ℤ) 0 ∧ F (liftProjection p)=liftProjection p ∧
          LiftedSaddleSplit (fderiv ℝ L p) ∧ HasLocalUnstableLiftGraph L p (k:ℤ) ∧
          UniformQuarterPlaqueApproach F p δ ∧
          ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
            UnstableCenterChartSourceAt L 0 highTop p (k:ℤ) D.source ∧
            D.HasNegativeCenterRate δ ε η ∧ SupportedStablePlaqueFor D δ ε η ∧ StableConeCaptureFor D ∧
            let m := D.law.map measurable_subtype_coe.aemeasurable
            Ergodic F (m : Measure State) ∧ 0 < (volume : Measure State) (supportedForwardBasin F m) := by
  obtain ⟨k₁,h₁⟩ := perturbed_plaques_access_continued_quarter_quantitative P hδ hδ' hν hν' hεB hB₀ hμ hμρ
  obtain ⟨k₂,h321,h₂⟩ := concrete_precritical_pos_physical_basin_for_source (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨max k₁ k₂,fun k hk => ?_⟩
  have hk₂ : k₂≤k := (le_max_right _ _).trans hk
  have hk' : 2≤k := by have := h321.trans hk₂; omega
  obtain ⟨r₁,hr₁,ha⟩ := h₁ k ((le_max_left _ _).trans hk)
  obtain ⟨r₂,hr₂,hb⟩ := h₂ k hk₂
  let r := min r₁ (min r₂ δ)
  refine ⟨r,lt_min hr₁ (lt_min hr₂ hδ),fun L F hL hF hDeck hLift hIn hNear => ?_⟩
  have smaller (s : ℝ) (hs : r ≤ s) :
      UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop s :=
    ⟨fun q hq => (hNear.map_error q hq).trans hs,
     fun q hq => (hNear.first_error q hq).trans hs,
     fun q hq => (hNear.second_error q hq).trans hs⟩
  obtain ⟨p,hpx,hpz,hShift,hFix,hSaddle,hUnstable,hAccess⟩ := ha L F hL hDeck hLift hIn
    (smaller r₁ (min_le_left _ _))
  have hExact (i : ℤ) (q : LiftState) :
      L (q+deckTranslation i 0)=L q+deckTranslation ((4*(k:ℤ)+1)*i) 0 := by
    simpa only [deckTranslation,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat,Int.cast_natCast]
      using nearby_lift_exact_deck hDeck hNear.map_error i 0 q
  have hWeak := (hUnstable.shrinking_horizontal_seed_prefixes hLift hExact).exists_future_record_limit hL.continuous hF hLift
  have hSup : UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1))
      (UnstableCenterChartSourceAt L 0 highTop p (k:ℤ)) :=
    unstable_upperBand_source_supply hk' hδ.le hδ' ν ε η μ hL hF hLift hIn
    (fun q hq => (hNear.first_error q hq).trans ((min_le_right r₁ _).trans (min_le_right r₂ δ)))
    hExact (Ioo_subset_Icc_self hpz) hWeak
  obtain ⟨D,hSource,hRate,hPlaque,hCone,_⟩ := hb μ hμ hμρ L F hL hF hDeck hLift hIn
    (smaller r₂ ((min_le_right r₁ _).trans (min_le_left r₂ δ))) _ hSup
  have hSupported := hPlaque.to_supported hF hLift
  exact ⟨p,hpx,hpz,hShift,hFix,hSaddle,hUnstable,hAccess,D,hSource,hRate,hSupported,hSupported.captures_nearby_cones hL hF hLift hCone,
    D.physical_law_ergodic hF.measurable,physical_supported_basin_pos_of_local_stable_plaque_for
      hL hF hLift D hSupported hCone⟩

#print axioms unstable_upperBand_source_supply
#print axioms physical_supported_basin_pos_of_local_stable_plaque_for
#print axioms SupportedStablePlaqueFor.captures_nearby_cones
#print axioms concrete_precritical_unstable_physical_law

end
end BasinCrisis
