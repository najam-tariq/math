import NT.DynamicalSystems.BasinCrisis.MeasurablePlaqueHoles

namespace BasinCrisis

open Set Filter Function MeasureTheory Real
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

/-- Weak empirical convergence is unaffected by dropping one
iterate of the forward orbit. -/
theorem forwardBasin_shift_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (m : ProbabilityMeasure X) (x : X) :
    F x∈forwardBasin F m ↔ x∈forwardBasin F m := by
  have hDiff (f : X →ᵇ ℝ) :
      Tendsto (fun n => (∫ y, f y ∂(orbitEmpirical F (F x) n : Measure X))-
        (∫ y, f y ∂(orbitEmpirical F x n : Measure X))) atTop (𝓝 0) := by
    have hb : Bornology.IsBounded (range f) := by
      apply Metric.isBounded_range_iff.2
      refine ⟨2*‖f‖,fun a b => ?_⟩
      rw [dist_eq_norm]
      linarith only [norm_sub_le (f a) (f b),f.norm_coe_le_norm a,f.norm_coe_le_norm b]
    simpa only [Function.comp_def,orbitEmpirical_test] using
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb F x).comp (tendsto_add_atTop_nat 1)
  change Tendsto (orbitEmpirical F (F x)) atTop (𝓝 m) ↔ Tendsto (orbitEmpirical F x) atTop (𝓝 m)
  simp only [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor <;> intro h f
  · simpa only [sub_sub_cancel,sub_zero] using (h f).sub (hDiff f)
  · simpa only [sub_add_cancel,zero_add] using (hDiff f).add (h f)

theorem forwardBasin_iterate_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (m : ProbabilityMeasure X) (x : X) (n : ℕ) :
    (F^[n]) x∈forwardBasin F m ↔ x∈forwardBasin F m := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',forwardBasin_shift_iff,ih]

private theorem volume_band_of_horizontal_ae (E : Set State) (hE : MeasurableSet E)
    (lo hi : ℝ)
    (hHoriz : ∀ (θ : Circle) (z : ℝ), z∈Icc lo hi →
      ∀ᵐ x ∂(volume : Measure Circle), (x,θ,z)∈E) :
    ∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow lo hi)), p∈E := by
  let μ : Measure Circle := volume
  let ν : Measure (Circle×ℝ) := volume
  let W := physicalWindow lo hi
  have hW : MeasurableSet W := measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)
  let S := W∩Eᶜ
  have hS : MeasurableSet S := hW.inter hE.compl
  let V : Set ((Circle×ℝ)×Circle) := Prod.swap ⁻¹' S
  have hV : MeasurableSet V := hS.preimage measurable_swap
  have hVolV : ν.prod μ V=0 := by
    apply Measure.measure_prod_null_of_ae_null hV
    filter_upwards with z
    change μ (Prod.mk z ⁻¹' V)=0
    by_cases hz : z.2∈Icc lo hi
    · have hAE := hHoriz z.1 z.2 hz
      have ha : ∀ᵐ x ∂μ, x∉Prod.mk z ⁻¹' V := by
        filter_upwards [hAE] with x hx hBad
        have hs : (x,z)∈S := hBad
        exact hs.2 hx
      exact ae_iff.1 ha |> fun h => by simpa only [not_not,setOf_mem_eq] using h
    · apply measure_mono_null (t := ∅) _ measure_empty
      intro x hx
      have hs : (x,z)∈S := hx
      exact (hz hs.1).elim
  have h0 : (volume : Measure State) S=0 := by
    have hEq := (Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).measure_preimage hS.nullMeasurableSet
    exact hEq.symm.trans hVolV
  have hAE : ∀ᵐ p ∂(volume : Measure State), p∉S := ae_iff.2 (by simpa only [not_not,setOf_mem_eq] using h0)
  apply (ae_restrict_iff' hW).2
  filter_upwards [hAE] with x hx hPhys
  by_contra hno
  exact hx ⟨hPhys,hno⟩

set_option maxHeartbeats 1400000 in
/-- If long complete forward plaques carry a fixed positive
fraction of the same basin, expansion and distortion promote
that fraction to full relative volume in the physical band. -/
theorem full_volume_of_invariant_plaque_fractions
    (F : State→State) (L : LiftState→LiftState)
    (hL : ContDiff ℝ 2 L) (hLift : Semiconj liftProjection L F)
    {lo hi : ℝ} (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (hCone : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (E : Set State) (hE : MeasurableSet E)
    (hBack : ∀ (n : ℕ) (x : State), (F^[n]) x∈E → x∈E)
    {W c : ℝ} (hW : 0<W) (hc : 0<c) (hc₁ : c≤1)
    (N : ℕ)
    (hHits : ∀ (z : CenterVector), z.2∈Icc lo hi → ∀ n≥N, ∀ t : ℝ,
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc t (t+W) ∧ ENNReal.ofReal (c*W)≤volume U ∧
        ∀ a : ℝ, (((L^[n]) (a,z))).1∈U →
          liftProjection ((L^[n]) (a,z))∈E) :
    ∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow lo hi)), p∈E := by
  refine volume_band_of_horizontal_ae E hE lo hi (fun θ z hz => ?_)
  obtain ⟨θ',_,hθ'⟩ := AddCircle.eq_coe_Ico θ
  let w : CenterVector := (θ',z)
  let s (t : ℝ) : State := ((t:Circle),θ,z)
  let g (n : ℕ) (a : ℝ) := (((L^[n]) (a,w))).1
  have hProj (n : ℕ) (a : ℝ) : liftProjection ((L^[n]) (a,w))=(F^[n]) (s a) := by
    rw [hLift.iterate_right n]
    change (F^[n]) ((a:Circle),(θ':Circle),z)=(F^[n]) ((a:Circle),θ,z)
    rw [hθ']
  have hTraj (n : ℕ) (a : ℝ) : (L^[n]) (a,w)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[n]) (a,w))∈physicalWindow lo hi
    rw [hProj]
    exact (hIn.iterate n) hz
  obtain ⟨J,D,hD,hG₀,hG,hStep,hExp,hLog⟩ := lifted_horizontal_jacobian L hL hCone w hTraj
  obtain ⟨hExp',hLog'⟩ := horizontal_iterate_log_distortion g J hCone.expander hD hG₀ hG hStep hExp hLog
  let D₀ := D/(Λ-1)
  let K := exp (D₀*W)
  have hD₀ : 0≤D₀ := div_nonneg hD (sub_nonneg.mpr hCone.expander.le)
  have hK : 1≤K := one_le_exp_iff.mpr (mul_nonneg hD₀ hW.le)
  have hDist (n : ℕ) (u v : ℝ) (h : |g n u-g n v|≤W) :
      deriv (g n) u≤K*deriv (g n) v := by
    have hh := (abs_le.mp (hLog' n u v)).2.trans (mul_le_mul_of_nonneg_left h hD₀)
    have hPos (x : ℝ) : 0<deriv (g n) x :=
      (pow_pos (zero_lt_one.trans hCone.expander) _).trans_le (hExp' n x)
    have hL' : log (deriv (g n) u)≤D₀*W+log (deriv (g n) v) := by linarith only [hh]
    have he := exp_le_exp.mpr hL'
    rwa [exp_add,exp_log (hPos u),exp_log (hPos v)] at he
  let Bad : Set Circle := (fun x : Circle => (x,θ,z)) ⁻¹' Eᶜ
  have hBad : MeasurableSet Bad := hE.compl.preimage ((continuous_id.prodMk continuous_const).measurable)
  let Q : ℝ→Circle := (↑)
  let S := Q ⁻¹' Bad
  have hS : MeasurableSet S := hBad.preimage (AddCircle.continuous_mk' (p:=1)).measurable
  have hImage (n : ℕ) (hn : n≥N) (t : ℝ) :
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc t (t+W) ∧
        ENNReal.ofReal (c*W)≤volume U ∧ Disjoint S (g n ⁻¹' U) := by
    obtain ⟨U,hU,hWidth,hMass,hEq⟩ := hHits w hz n hn t
    refine ⟨U,hU,hWidth,hMass,Set.disjoint_left.mpr fun a ha hga => ?_⟩
    have h' := hEq a hga
    rw [hProj] at h'
    exact ha (hBack n (s a) h')
  have hNull : volume S=0 := measure_zero_of_expanding_measurable_image_holes S hS g hCone.expander
    hK hW hc hc₁ hG hExp' hDist N hImage
  have hNullC : volume Bad=0 := by
    rw [AddCircle.add_projection_respects_measure (T:=1) 0 hBad]
    exact measure_mono_null inter_subset_left hNull
  exact ae_iff.2 (by simpa only [Bad,mem_preimage,mem_compl_iff,not_not] using hNullC)

theorem full_volume_basin_of_plaque_fractions
    (F : State→State) (L : LiftState→LiftState)
    (hF : Continuous F) (hL : ContDiff ℝ 2 L) (hLift : Semiconj liftProjection L F)
    {lo hi : ℝ} (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (hCone : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (m : ProbabilityMeasure State) {W c : ℝ} (hW : 0<W) (hc : 0<c) (hc₁ : c≤1)
    (N : ℕ)
    (hHits : ∀ (z : CenterVector), z.2∈Icc lo hi → ∀ n≥N, ∀ t : ℝ,
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc t (t+W) ∧ ENNReal.ofReal (c*W)≤volume U ∧
        ∀ a : ℝ, (((L^[n]) (a,z))).1∈U →
          liftProjection ((L^[n]) (a,z))∈forwardBasin F m) :
    ∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow lo hi)), p∈forwardBasin F m :=
  full_volume_of_invariant_plaque_fractions F L hL hLift hIn hCone
    (forwardBasin F m) (forwardBasin_measurable_of_continuous hF m)
    (fun n x => (forwardBasin_iterate_iff F m x n).mp) hW hc hc₁ N hHits

#print axioms forwardBasin_shift_iff
#print axioms forwardBasin_iterate_iff
#print axioms full_volume_of_invariant_plaque_fractions
#print axioms full_volume_basin_of_plaque_fractions

end
end BasinCrisis
