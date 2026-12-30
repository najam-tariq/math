import NT.DynamicalSystems.BasinCrisis.UnstableArcLiftMatch

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 2000000 in
/-- For one selected supported basin and one specified fixed graph,
a uniform number of crop-transform steps followed by a fixed finite
itinerary places a measured interval set in that basin. -/
theorem StableConeCaptureFor.fixed_itinerary
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow 0 highTop) Λ A B H)
    {law : RealizedBandCenterLaw L F 0 highTop hIn} (hCapture : StableConeCaptureFor law)
    {p : LiftState} {r ρ : ℝ} (hρ : 0<ρ) (hrρ : r≤ρ)
    {g : LocalLiftGraphSpace p r ρ} (hSource : law.source=CenterChartSource.unstable L 0 highTop p g)
    (hBand : ∀ (f : LocalLiftGraphSpace p r ρ) (x : LocalGraphBase r),
      liftProjection (liftGraphPoint p f x)∈physicalWindow 0 highTop)
    {κ : ℝ≥0} {T : LocalLiftGraphSpace p r ρ→LocalLiftGraphSpace p r ρ}
    (hT : ContractingWith κ T) (hg : IsFixedPt T g) :
    ∃ (N k : ℕ) (mass : ℝ≥0∞), 0 < mass ∧
      ∀ f : LocalLiftGraphSpace p r ρ, ∃ (j : ℤ) (U : Set ℝ), MeasurableSet U ∧
        U⊆Icc (0:ℝ) 1 ∧ mass≤volume U ∧
        ∀ x∈U, ∃ y : LocalGraphBase r,
          let q := forwardLiftGraphPoint L p k ((T^[N]) f,y)
          q.1=(j:ℝ)+x ∧
          liftProjection q∈supportedForwardBasin F (law.law.map measurable_subtype_coe.aemeasurable) := by
  obtain ⟨Γ,K,t,v,a,c,_,ha,ha',hc,ht,hTail,hLocal,hMargin,hV,hCap⟩ := hCapture
  have ht' : t.Nonempty := nonempty_of_measure_ne_zero ht.ne'
  let d := 2*a
  let ε := a/16
  have hε : 0<ε := by dsimp [ε]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hWin (x : ℝ) (hx : x∈t) : Icc (x-a) (x+a)⊆Icc d (1-d) := by
    have h1 := (hMargin x hx) (show x-4*a∈Icc (x-4*a) (x+4*a) from ⟨le_rfl,by linarith only [ha]⟩)
    have h2 := (hMargin x hx) (show x+4*a∈Icc (x-4*a) (x+4*a) from ⟨by linarith only [ha],le_rfl⟩)
    intro y hy
    change 0<x-4*a ∧ x-4*a<1 at h1
    change 0<x+4*a ∧ x+4*a<1 at h2
    change d≤y ∧ y≤1-d
    dsimp only [d]
    exact ⟨by linarith only [h1.1,hy.1,ha],by linarith only [h2.2,hy.2,ha]⟩
  have hSub : Icc d (1-d)⊆Icc (0:ℝ) 1 :=
    fun _ h => ⟨hd.le.trans h.1,h.2.trans (sub_le_self _ hd.le)⟩
  have hd' : d≤1-d := by
    obtain ⟨x,hx⟩ := ht'
    have hh := hWin x hx (show x∈Icc (x-a) (x+a) from
      ⟨by linarith only [ha],by linarith only [ha]⟩)
    exact hh.1.trans hh.2
  have hSet : Γ∈unstableForwardTailCharts L p g 0 := by
    have hh := hTail 0
    rwa [hSource] at hh
  obtain ⟨k,_,j,arc,_,hArc⟩ := unstableForwardTailCharts_exact_arc_approx hL hLift hIn D (hBand g) hSet hε
  obtain ⟨N,hN⟩ := local_crop_fixed_iterate_close hL.continuous hρ hrρ hT hg k hε
  let μ := (volume : Measure ℝ) t/ENNReal.ofReal c
  have hμ : 0<μ := ENNReal.div_pos ht.ne' ENNReal.ofReal_ne_top
  refine ⟨N,k,μ,hμ,fun f => ?_⟩
  let fN := (T^[N]) f
  obtain ⟨z,hz,hAt,hZ⟩ := finite_forward_arc_continues_on_collar hL hLift hIn D
    (hBand g) (hBand fN) k j arc (fun x => (hArc x).1) hd hd'
    (by dsimp only [ε,d]; linarith only [ha]) (fun x => (hN N le_rfl f x).le)
  have hBaseNear (x : ℝ) (hx : x∈t) : dist (liftProjection (x,z x)) (liftProjection (x,v x))≤3*ε := by
    obtain ⟨s,hs,he,hp⟩ := hLocal x hx
    have hs₀ : s.val∈Icc d (1-d) := by
      rw [he]
      exact hWin x hx ⟨by linarith only [ha],by linarith only [ha]⟩
    let q := forwardLiftGraphPoint L p k (g,arc s)
    have hP : liftProjection (x,z x)=liftProjection ((j:ℝ)+x,z x) := by
      rw [show (((j:ℝ)+x,z x):LiftState)=(x,z x)+deckTranslation j 0 by simp [deckTranslation,add_comm],
        liftProjection_add_horizontal_deck]
    have h₁ : dist (liftProjection (x,z x)) (liftProjection q)≤2*ε := by
      rw [hP]
      refine (liftProjection_dist_le _ _).trans ?_
      have hHoriz : q.1=(j:ℝ)+x := (hArc s).1.trans (by rw [he])
      have hCenter := hZ s hs₀
      rw [he] at hCenter
      rw [Prod.dist_eq,←hHoriz,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
      exact hCenter
    have h₂ : dist (liftProjection q) (liftProjection (x,v x))<ε := by
      rw [hp]
      exact (hArc s).2
    exact (dist_triangle _ (liftProjection q) _).trans (by linarith only [h₁,h₂])
  have htK : t⊆Icc d (1-d) :=
    fun x hx => hWin x hx ⟨by linarith only [ha],by linarith only [ha]⟩
  obtain ⟨l,hLip,hNear⟩ := match_small_cone_angle_lift t ht' v z ha ha'
    (by positivity : 0≤3*ε) (by dsimp only [ε]; linarith only [ha] : 3*ε≤a)
    hV htK hz hBaseNear
  obtain ⟨U,hMeas,hU,hSupport,hMass⟩ :=
    hCap d (1-d) (fun x => z x-((l:ℝ),0)) hLip hWin
      (fun x hx => (hNear x hx).trans (by dsimp only [ε]; linarith only [ha]))
  have hC : ENNReal.ofReal c≠0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hc)).ne'
  refine ⟨j,U,hMeas,hU.trans hSub,(ENNReal.div_le_iff' hC ENNReal.ofReal_ne_top).mpr hMass,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hAt x (hU hx)
  refine ⟨y,?_,?_⟩
  · exact congrArg Prod.fst hy
  · rw [hy,show (((j:ℝ)+x,z x):LiftState)=(x,z x-((l:ℝ),0))+deckTranslation j l by
      apply Prod.ext
      · simp [deckTranslation,add_comm]
      · exact (sub_add_cancel _ _).symm,liftProjection_add_deck_pair]
    exact hSupport x hx

#print axioms StableConeCaptureFor.fixed_itinerary

end
end BasinCrisis
