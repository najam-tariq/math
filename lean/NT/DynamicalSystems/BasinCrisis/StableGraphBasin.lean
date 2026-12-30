import NT.DynamicalSystems.BasinCrisis.LiftedStableGraph

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

theorem orbitEmpirical_map_semiconj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X→X} {G : Y→Y} {f : X→Y} (hf : Measurable f) (h : Semiconj f F G) (x : X) (n : ℕ) :
    (orbitEmpirical F x n).map hf.aemeasurable=orbitEmpirical G (f x) n := by
  rw [orbitEmpirical,orbitEmpirical,plaqueAverage_map _ hf n]
  congr 1
  funext i
  apply Subtype.ext
  change (Measure.dirac ((F^[i]) x)).map f=Measure.dirac ((G^[i]) (f x))
  rw [Measure.map_dirac' hf,h.iterate_right]

theorem forwardBasin_map_semiconj {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {F : X→X} {G : Y→Y} {f : X→Y} (hf : Continuous f) (h : Semiconj f F G)
    {m : ProbabilityMeasure X} {x : X} (hx : x∈forwardBasin F m) :
    f x∈forwardBasin G (m.map hf.measurable.aemeasurable) := by
  have hh := ((ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hx)
  change Tendsto (orbitEmpirical G (f x)) atTop (𝓝 (m.map hf.measurable.aemeasurable))
  simpa only [Function.comp_def,orbitEmpirical_map_semiconj hf.measurable h] using hh

theorem RealizedBandCenterLaw.physical_law_ergodic
    {L : LiftState→LiftState} {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) (hF : Measurable F) :
    Ergodic F ((D.law : Measure (BandState lo hi)).map Subtype.val) := by
  have hM : MeasurePreserving (Subtype.val : BandState lo hi→State)
      (D.law : Measure (BandState lo hi)) ((D.law : Measure (BandState lo hi)).map Subtype.val) :=
    ⟨measurable_subtype_coe,rfl⟩
  exact hM.ergodic_of_ergodic_semiconj D.ergodic hF (fun _ => rfl)

/-- Tracking the physical orbit of a generic point puts the
shadowing point in the ambient physical basin. A compact enlarged
slab contains both orbits; the shadowing point need not stay in
the original forward-invariant upper band. -/
theorem lifted_shadow_in_physical_basin {L : LiftState→LiftState} {F : State→State}
    {lo hi : ℝ} {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (hLift : Semiconj liftProjection L F) {p q : LiftState} (hp : p.2.2∈Icc lo hi)
    {m : ProbabilityMeasure (BandState lo hi)}
    (hx : (⟨liftProjection p,hp⟩ : BandState lo hi)∈forwardBasin (bandDynamics F lo hi hIn) m)
    {C kappa : ℝ} (hC : 0≤C) (hκ : 0<kappa)
    (hBound : ∀ j : ℕ, ‖(L^[j]) q-(L^[j]) p‖≤C*exp (-kappa*(j:ℝ))) :
    liftProjection q∈forwardBasin F (m.map measurable_subtype_coe.aemeasurable) := by
  let G := bandDynamics F lo hi hIn
  let s := (⟨liftProjection p,hp⟩ : BandState lo hi)
  have hProj : Semiconj (Subtype.val : BandState lo hi→State) G F := fun _ => rfl
  have hBasin := forwardBasin_map_semiconj (f:=Subtype.val) continuous_subtype_val hProj hx
  let K := physicalWindow (lo-C) (hi+C)
  have hK : IsCompact K := slab_compact _ _
  have hBoth (j : ℕ) : ((F^[j]) (liftProjection p))∈K ∧ ((F^[j]) (liftProjection q))∈K := by
    have hIn' : ((F^[j]) (liftProjection p))∈physicalWindow lo hi := by
      have h := ((G^[j]) s).property
      rw [hProj.iterate_right] at h
      exact h
    have hD : dist ((F^[j]) (liftProjection q)) ((F^[j]) (liftProjection p))≤C := by
      rw [←hLift.iterate_right,←hLift.iterate_right]
      have he : exp (-kappa*(j:ℝ))≤1 := exp_le_one_iff.mpr
        (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hκ.le (Nat.cast_nonneg j)))
      have hn : dist ((L^[j]) q) ((L^[j]) p)≤C*exp (-kappa*(j:ℝ)) := by
        simpa only [dist_eq_norm] using hBound j
      exact (liftProjection_dist_le _ _).trans (hn.trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC))
    let x := (F^[j]) (liftProjection p)
    let y := (F^[j]) (liftProjection q)
    have hD' : |y.2.2-x.2.2|≤C := by
      change dist y x≤C at hD
      rw [dist_eq_norm] at hD
      exact (norm_snd_le (y-x).2).trans ((norm_snd_le (y-x)).trans hD)
    have hD'' := abs_le.mp hD'
    change x.2.2∈Icc lo hi at hIn'
    change x.2.2∈Icc (lo-C) (hi+C) ∧ y.2.2∈Icc (lo-C) (hi+C)
    exact ⟨⟨by linarith only [hC,hIn'.1],by linarith only [hC,hIn'.2]⟩,
      ⟨by linarith only [hD''.1,hIn'.1],by linarith only [hD''.2,hIn'.2]⟩⟩
  exact forwardBasin_of_asymptotic_on_compact hK (Eventually.of_forall hBoth) hBasin
    ((projected_tracking_of_lifted_bound hLift hκ hBound).congr (fun _ => dist_comm _ _))

theorem HasLiftedStableGraphAt.in_physical_basin
    {L : LiftState→LiftState} {F : State→State}
    {lo hi : ℝ} {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (hLift : Semiconj liftProjection L F) {p : LiftState} (hp : p.2.2∈Icc lo hi)
    {m : ProbabilityMeasure (BandState lo hi)}
    (hx : (⟨liftProjection p,hp⟩ : BandState lo hi)∈forwardBasin (bandDynamics F lo hi hIn) m)
    {kappa r B : ℝ} (hκ : 0<kappa) (hr : 0≤r)
    (h : HasLiftedStableGraphAt L p kappa r B) :
    HasLiftedStableGraphAt L p kappa r B
      (liftProjection ⁻¹' forwardBasin F (m.map measurable_subtype_coe.aemeasurable)) := by
  obtain ⟨J,N,hCenter,hN,g,hZero,hLip,hQuad,_,hTrack⟩ := h
  exact ⟨J,N,hCenter,hN,g,hZero,hLip,hQuad,fun s =>
    lifted_shadow_in_physical_basin hLift hp hx (mul_nonneg (by norm_num) (apply_nonneg _ _))
      hκ (hTrack s),hTrack⟩

#print axioms orbitEmpirical_map_semiconj
#print axioms forwardBasin_map_semiconj
#print axioms RealizedBandCenterLaw.physical_law_ergodic
#print axioms lifted_shadow_in_physical_basin
#print axioms HasLiftedStableGraphAt.in_physical_basin

end
end BasinCrisis
