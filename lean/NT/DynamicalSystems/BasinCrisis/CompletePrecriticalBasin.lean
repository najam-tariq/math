import NT.DynamicalSystems.BasinCrisis.BasinFullLiftedPlaque

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 1400000 in
theorem coupled_seed_image_cone_graph
    {k : ℕ} (hk : 321≤k)
    {δ ν ε η μ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftHeightBand 0 highTop) Λ A B H)
    (hNear : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤δ)
    (z : CenterVector) (hz : z.2∈Icc 0 highTop) (n : ℕ) :
    ∃ v : ℝ→CenterVector, LipschitzWith 1 v ∧
      (∀ x : ℝ, (v x).2∈Icc 0 highTop) ∧
      (∀ x y : ℝ, dist ((v x).1:Circle) ((v y).1:Circle)≤(δ/320)*|x-y|) ∧
      ∀ x : ℝ, (L^[n]) (x,z)=(((L^[n]) (x,z)).1,v (((L^[n]) (x,z)).1)) := by
  have hOrb (k : ℕ) (x : ℝ) : (L^[k]) (x,z)∈liftHeightBand 0 highTop := by
    change liftProjection ((L^[k]) (x,z))∈physicalWindow 0 highTop
    rw [hLift.iterate_right]
    exact (hIn.iterate k) hz
  let g (n : ℕ) (x : ℝ) := ((L^[n]) (x,z)).1
  obtain ⟨J,C,hC,h₀,hg,hStep,hJ,hLog⟩ := lifted_horizontal_jacobian L hL D z hOrb
  have hGrow := (horizontal_iterate_log_distortion g J D.expander hC h₀ hg hStep hJ hLog).1
  have hΛ : 0<Λ := zero_lt_one.trans D.expander
  have hMono : StrictMono (g n) :=
    strictMono_of_deriv_pos (fun t => (pow_pos hΛ _).trans_le (hGrow n t))
  have hSurj : Surjective (g n) :=
    surjective_of_uniform_deriv_lower _ (hg n) (fun x => (one_le_pow₀ D.expander.le).trans (hGrow n x))
  choose u hu using hSurj
  let v (x : ℝ) := ((L^[n]) (u x,z)).2
  have hv : LipschitzWith 1 v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact (norm_snd_le ((L^[n]) (u x,z)-(L^[n]) (u y,z))).trans (by
      have h := lifted_orbit_distance_le_horizontal L hL D z hOrb n (u x) (u y)
      change dist ((L^[n]) (u x,z)) ((L^[n]) (u y,z))≤|g n (u x)-g n (u y)| at h
      simpa only [dist_eq_norm,hu,Real.norm_eq_abs] using h)
  have hk₂ : 2≤k := by omega
  let S := 4*δ/(4*(k:ℝ)-1)
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk₂
  have hS : 0≤S := div_nonneg (by positivity) (by linarith only [hk'])
  have hSmall : S≤δ/320 := angular_cone_small hk hδ
  have hAngle (x y : ℝ) : dist ((v x).1:Circle) ((v y).1:Circle)≤(δ/320)*|x-y| := by
    let e := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hh := lifted_center_observable_width L hL D e hS
      (fun p hp w hw hw' => angular_slope_step_of_reference_near hk₂ hδ hδ' ν ε η μ L p w hw
        (hNear p hp) hw') z hOrb n (u x) (u y)
    change |(v x).1-(v y).1|≤S*|g n (u x)-g n (u y)| at hh
    rw [hu,hu] at hh
    have hQ : dist ((v x).1:Circle) ((v y).1:Circle)≤|(v x).1-(v y).1| := by
      rw [dist_eq_norm,←AddCircle.coe_sub,←Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    exact hQ.trans (hh.trans (mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)))
  refine ⟨v,hv,fun x => hOrb n (u x),hAngle,fun x => ?_⟩
  have he : u (g n x)=x := hMono.injective (hu (g n x))
  apply Prod.ext
  · rfl
  · change ((L^[n]) (x,z)).2=((L^[n]) (u (g n x),z)).2
    rw [he]

set_option maxHeartbeats 1100000 in
/-- A uniform supported-basin length on lifted length-two plaques gives
full relative physical volume and one common forward cluster set. -/
theorem full_supported_basin_from_lifted_length
    {k : ℕ} (hk : 321≤k) {δ ν ε η μ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L) (hF : Continuous F)
    (hLift : Semiconj liftProjection L F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftHeightBand 0 highTop) Λ A B H)
    (hNear : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤δ)
    (m : ProbabilityMeasure State) {mass : ℝ≥0∞} (hMass : 0 < mass)
    (hLength : ∀ (a : ℝ) (v : ℝ→CenterVector), LipschitzOnWith 1 v (Icc a (a+2)) →
      (∀ x∈Icc a (a+2), (v x).2∈Icc 0 highTop) →
      (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2),
        dist ((v x).1:Circle) ((v y).1:Circle)≤(δ/320)*|x-y|) →
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc a (a+2) ∧ mass≤volume U ∧
        ∀ x∈U, liftProjection (x,v x)∈supportedForwardBasin F m) :
    ∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow 0 highTop)),
      p∈forwardBasin F m ∧ forwardClusterSet F p=(m : Measure State).support := by
  let w := min mass 1
  have hw : 0<w := lt_min hMass zero_lt_one
  have hw₁ : w≤1 := min_le_right _ _
  have hwTop : w≠∞ := (hw₁.trans_lt ENNReal.one_lt_top).ne
  let c := w.toReal/2
  have hc : 0<c := half_pos (ENNReal.toReal_pos hw.ne' hwTop)
  have hc₁ : c≤1 := by
    have h := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠∞) hw₁
    rw [ENNReal.toReal_one] at h
    dsimp only [c]
    linarith only [h]
  have he : ENNReal.ofReal (c*2)=w := by
    rw [show c*2=w.toReal by dsimp [c]; ring,ENNReal.ofReal_toReal hwTop]
  apply full_volume_common_limit_of_plaque_fractions F L hF hL hLift hIn D m
    (W:=2) (c:=c) (by norm_num) hc hc₁ 0
  intro z hz n _ t
  obtain ⟨v,hV,hHeight,hPhase,hId⟩ := coupled_seed_image_cone_graph hk hδ hδ' hL hLift hIn D hNear z hz n
  obtain ⟨U,hU,hSub,hLen,hGet⟩ := hLength t v hV.lipschitzOnWith (fun x _ => hHeight x)
    (fun x _ y _ => hPhase x y)
  refine ⟨U,hU,hSub,he ▸ ((min_le_left mass 1).trans hLen),fun x hx => ?_⟩
  rw [hId]
  exact hGet _ hx

set_option maxHeartbeats 1600000 in
/-- Under the upper-band trapping hypothesis, one law selected from
the actual continued unstable graph has full relative basin volume
and its support is the common forward cluster set. -/
theorem concrete_precritical_common_supported_basin
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ (p : LiftState) (law : RealizedBandCenterLaw L F 0 highTop hIn),
          p.2.2∈Ioo 0 highTop ∧ L p=p+deckTranslation (k:ℤ) 0 ∧
          F (liftProjection p)=liftProjection p ∧
          UnstableCenterChartSourceAt L 0 highTop p (k:ℤ) law.source ∧
          law.HasNegativeCenterRate δ ε η ∧
          let m := law.law.map measurable_subtype_coe.aemeasurable
          Ergodic F (m : Measure State) ∧
          ∀ᵐ x ∂((volume : Measure State).restrict (physicalWindow 0 highTop)),
            x∈forwardBasin F m ∧ forwardClusterSet F x=(m : Measure State).support := by
  obtain ⟨k₁,h₁⟩ := concrete_precritical_unstable_physical_law P hδ hδ' hν hν' hεB hB₀ hμ hμρ
  obtain ⟨k₂,B,hB,h₂⟩ := uniform_reference_coupled_blocks δ ν ε η μ 0 highTop
  refine ⟨max 321 (max k₁ k₂),fun k hk => ?_⟩
  have hk₀ : 321≤k := (le_max_left _ _).trans hk
  have hk₁ : k₁≤k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₂ : k₂≤k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨r₁,hr₁,hn⟩ := h₁ k hk₁
  obtain ⟨_,H,hUniform⟩ := h₂ k hk₂
  let r := min r₁ (min δ 1)
  have hr : 0<r := lt_min hr₁ (lt_min hδ zero_lt_one)
  have hrδ : r≤δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁' : r≤1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,fun L F hL hF hDeck hLift hIn hNear => ?_⟩
  have hNear₁ : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r₁ :=
    ⟨fun q hq => (hNear.map_error q hq).trans (min_le_left _ _),
      fun q hq => (hNear.first_error q hq).trans (min_le_left _ _),
      fun q hq => (hNear.second_error q hq).trans (min_le_left _ _)⟩
  obtain ⟨p,_,hp,hShift,hFix,_,_,hApproach,law,hSource,hRate,_,hCapture,hErgodic,_⟩ :=
    hn L F hL hF hDeck hLift hIn hNear₁
  have hBnd := hUniform L hr.le hr₁' hNear.first_error hNear.second_error
  obtain ⟨M',_,hM,_,hMax⟩ := derivative_bounds_on_lift_band L hL hDeck 0 highTop
  have hExact (i l : ℤ) (q : LiftState) :
      L (q+deckTranslation i l)=L q+deckTranslation ((4*(k:ℤ)+1)*i) l := by
    simpa only [deckTranslation,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat,Int.cast_natCast]
      using nearby_lift_exact_deck hDeck hNear.map_error i l q
  obtain ⟨mass,hMass,hLen⟩ := uniform_supported_basin_length_on_lifted_plaques hL hF hLift hBnd.1
    (le_max_left (1:ℝ) M') (fun q hq => (hMax q hq).1.trans (le_max_right _ _))
    hExact hApproach hSource hCapture
  exact ⟨p,law,hp,hShift,hFix,hSource,hRate,hErgodic,full_supported_basin_from_lifted_length
    hk₀ hδ.le hδ' hL hF hLift hIn hBnd.1
      (fun q hq => (hNear.first_error q hq).trans hrδ) _ hMass hLen⟩

#print axioms concrete_precritical_common_supported_basin
#print axioms coupled_seed_image_cone_graph
#print axioms full_supported_basin_from_lifted_length

end
end BasinCrisis
