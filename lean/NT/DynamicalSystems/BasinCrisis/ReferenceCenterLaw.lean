import NT.DynamicalSystems.BasinCrisis.AngularChartCarry
import NT.DynamicalSystems.BasinCrisis.ReferenceHorizontalDefect
import NT.DynamicalSystems.BasinCrisis.ReferenceHeightStatistics
import Mathlib.MeasureTheory.Integral.Prod

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

def stateAtChart (lo hi : ℝ) (u : HistoryCharts (BandState lo hi)×PlaqueInterval) : State :=
  ((u.1 0).1 u.2 : BandState lo hi)

theorem stateAtChart_continuous (lo hi : ℝ) : Continuous (stateAtChart lo hi) :=
  continuous_subtype_val.comp ((continuous_apply 0).comp chartEvaluation_continuous)

set_option maxHeartbeats 650000 in
/-- Any law on the limiting tilted charts with the uniform
horizontal conditional has the reference Haar marginal and
the negative mean angular logarithm. -/
theorem uniform_chart_law_angular_stats (lo hi : ℝ) {δ S : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (hS : 0≤S) (hSmall : S≤δ/320)
    (ζ : ProbabilityMeasure (HistoryCharts (BandState lo hi)×PlaqueInterval))
    (hUniform : (ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)) =
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)))
    (hWrap : (ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0)
    (hAngle : (ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartAngleBound lo hi S)ᶜ)=0) :
    let m := (ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)).map (stateAtChart lo hi)
    MeasurePreserving (Prod.fst : State→Circle) m volume ∧
      (∫ p, log (physicalAngularMultiplier δ p) ∂m)≤-δ^2/16 := by
  let X := BandState lo hi
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow lo hi) from slab_compact lo hi)
  let J := HistoryCharts X × PlaqueInterval
  let x := stateAtChart lo hi
  let q : PlaqueInterval→Circle := fun s => ((s:ℝ):Circle)
  let ρ := (ζ : Measure J).map Prod.fst
  let dx := (unitPlaqueLength : Measure PlaqueInterval)
  let m := (ζ : Measure J).map x
  have hx : Continuous x := stateAtChart_continuous lo hi
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hZ : (ζ : Measure J)=ρ.prod dx := hUniform
  have hW : ∀ᵐ u ∂(ζ : Measure J), u.1∈chartWrapSet (bandHorizontal lo hi) := ae_iff.mpr hWrap
  refine ⟨⟨continuous_fst.measurable,?_⟩,?_⟩
  · change m.map Prod.fst=volume
    rw [Measure.map_map continuous_fst.measurable hx.measurable]
    have hE : Prod.fst ∘ x=ᵐ[(ζ : Measure J)] q ∘ Prod.snd :=
      hW.mono (fun {a} h => h a.2)
    rw [Measure.map_congr hE,←Measure.map_map unitPlaqueLength_circle.measurable measurable_snd,
      show (ζ : Measure J).map Prod.snd=(ρ.prod dx).map Prod.snd from congrArg _ hZ,
      Measure.map_snd_prod,measure_univ,one_smul]
    exact unitPlaqueLength_circle.map_eq
  · let f (p : State) := log (physicalAngularMultiplier δ p)
    have hf : Continuous f := physical_angular_log_continuous hδ.le hδ'
    let h : J→ℝ := f ∘ x
    have hh : Continuous h := hf.comp hx
    have hInt : Integrable h (ρ.prod dx) :=
      integrableOn_univ.mp (hh.continuousOn.integrableOn_compact isCompact_univ)
    change (∫ p, f p ∂m) ≤ _
    rw [integral_map (μ:=(ζ : Measure J)) hx.measurable.aemeasurable hf.aestronglyMeasurable]
    change (∫ u, h u ∂(ζ : Measure J)) ≤ _
    -- Use the product equality only in the measure, not in its defining marginal.
    calc
      _ = ∫ u, h u ∂ρ.prod dx := congrArg (fun (m : Measure J) => ∫ u, h u ∂m) hZ
      _ = ∫ Γ, (∫ t, h (Γ,t) ∂dx) ∂ρ := integral_prod _ hInt
      _ ≤ _ := by
        have hA : ∀ᵐ Γ ∂ρ, Γ∈chartAngleBound lo hi S ∧ Γ∈chartWrapSet (bandHorizontal lo hi) := by
          apply (ae_map_iff measurable_fst.aemeasurable
            ((chartAngleBound_closed lo hi S).measurableSet.inter
              (chartWrapSet_closed (bandHorizontal_cont lo hi)).measurableSet)).2
          exact (ae_iff.mpr hAngle).and hW
        have hBound : ∀ᵐ Γ ∂ρ, (∫ t, h (Γ,t) ∂dx)≤-δ^2/16 := by
          filter_upwards [hA] with Γ hΓ
          let θ (t : PlaqueInterval) := (((Γ 0).1 t : BandState lo hi) : State).2.1
          have hθ : Continuous θ :=
            continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp ((Γ 0).1.continuous)))
          have hTilt (s t : PlaqueInterval) : dist (θ s) (θ t)≤δ/320 := by
            have hd : dist s t≤1 := by
              change dist (s:ℝ) (t:ℝ)≤1
              rw [Real.dist_eq]
              exact abs_le.mpr ⟨by linarith only [s.prop.1,t.prop.2],by linarith only [s.prop.2,t.prop.1]⟩
            exact (hΓ.1 s t).trans ((mul_le_mul_of_nonneg_left hd hS).trans (by rwa [mul_one]))
          have hEq (t : PlaqueInterval) : h (Γ,t)=log (physicalAngularMultiplier δ (q t,θ t,0)) := by
            have hWrap' : (x (Γ,t)).1=q t := hΓ.2 t
            unfold h f
            change log (physicalAngularMultiplier δ ((x (Γ,t)).1,θ t,(x (Γ,t)).2.2))=_
            rw [hWrap']
            rfl
          simpa only [hEq] using physical_unit_plaque_angular_mean hδ hδ' θ hθ hTilt
        have hFinal := integral_mono_ae hInt.integral_prod_left (integrable_const _) hBound
        simpa only [integral_const,probReal_univ,one_smul] using hFinal

set_option maxHeartbeats 900000 in
/-- At the exact reference, the ergodic plaque law is a product
over its chart marginal and uniform horizontal length. Both
center log means are negative on its ergodic state projection. -/
theorem reference_ergodic_negative_center_means
    {δ ν ε η μ ρ B : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hμ : μ≤0) (hμρ : |μ|≤ρ)
    (hεB : ε*B < 1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ m : ProbabilityMeasure State,
      Ergodic (reference k δ ν ε η μ) (m : Measure State) ∧
      (∀ᵐ p ∂(m : Measure State),p∈upperBand) ∧
      MeasurePreserving (Prod.fst : State→Circle) (m : Measure State) volume ∧
      (∫ p, log (physicalAngularMultiplier δ p) ∂(m : Measure State))≤-δ^2/16 ∧
      (∫ p, log (1-ε*deriv radial p.2.2) ∂(m : Measure State))≤-(ε^2*η) := by
  obtain ⟨k₀,hCone⟩ := reference_lift_robust_cone δ ν ε η μ 0 highTop
  refine ⟨max k₀ 321,?_⟩
  intro k hk
  have hk₀ : k₀≤k := (le_max_left _ _).trans hk
  have hk₁ : 321≤k := (le_max_right _ _).trans hk
  let L := referenceRealLift k δ ν ε η μ
  let F := reference k δ ν ε η μ
  have hL : ContDiff ℝ 2 L := referenceRealLift_contDiff k δ ν ε η μ
  have hF : Continuous F := reference_continuous k δ ν ε η μ
  have hLift : Semiconj liftProjection L F := referenceRealLift_semiconj k δ ν ε η μ
  have hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop) := by
    rcases hμ.eq_or_lt with h|h
    · subst μ
      exact P.critical_upper
    · exact fun _ hp => openSlab_subset 0 highTop (P.precritical_strict hμρ h hp)
  obtain ⟨B',H,D'⟩ := hCone k hk₀ L hL (fun j l => ⟨_,referenceRealLift_deck k δ ν ε η μ j l⟩)
    (fun _ _ => by simp [L])
  have D₁ : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow 0 highTop) (4*(k:ℝ)) 1 B' H := D'
  have hCross (p : LiftState) (_ : p∈liftProjection ⁻¹' physicalWindow 0 highTop) (v : ℝ×ℝ) :
      |(fderiv ℝ L p (0,v)).1|≤0*‖v‖ := by
    unfold L
    rw [referenceRealLift_fderiv]
    simp
  have D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow 0 highTop) (4*(k:ℝ)) 0 B' H :=
    ⟨D₁.expander,le_rfl,D₁.centerBlock_nonneg,D₁.hessian_nonneg,
      by linarith only [D₁.curvature_room],D₁.expansion,D₁.cone,hCross,D₁.centerBlock,D₁.hessian⟩
  have hHx (p : LiftState) (_ : p∈liftProjection ⁻¹' physicalWindow 0 highTop)
      (v : ℝ×ℝ) (_ : ‖v‖≤1) : |(fderiv ℝ (fderiv ℝ L) p (1,v) (1,v)).1|≤0 := by
    unfold L
    rw [reference_horizontal_hessian_zero,abs_zero]
  let S := 4*δ/(4*(k:ℝ)-1)
  let R := chartAngleBound 0 highTop S
  have hk₂ : 2≤k := (by norm_num : 2≤321).trans hk₁
  have hKeep := coupled_chart_angle_property k hk₂ hδ.le hδ' ν ε η μ L hL F hLift 0 highTop hIn D
    (fun _ _ => by simpa [L] using hδ.le) (0,0) (by norm_num)
  obtain ⟨ζ,hErg,hMarg,hLo,hHi,hWrap,hGood,hAngle⟩ :=
    coupled_ergodic_full_plaque_law_with L hL F hF hLift 0 highTop hIn D le_rfl hHx
      (0,0) (by norm_num) R (chartAngleBound_closed 0 highTop S) hKeep
  let J := HistoryCharts (BandState 0 highTop)×PlaqueInterval
  let x := stateAtChart 0 highTop
  have hx := stateAtChart_continuous 0 highTop
  let m := ζ.map (f:=x) hx.measurable.aemeasurable
  have hUniform : (ζ : Measure J)=plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure J) := by
    apply le_antisymm
    · simpa only [mul_zero,zero_mul,add_zero,zero_div,Real.exp_zero,ENNReal.ofReal_one,one_smul] using hHi
    · simpa only [mul_zero,zero_mul,add_zero,zero_div,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_smul] using hLo
  have hS : 0≤S := by
    have hh : (321:ℝ)≤k := by exact_mod_cast hk₁
    exact div_nonneg (by positivity) (by linarith only [hh])
  obtain ⟨hHor,hAng⟩ :=
    uniform_chart_law_angular_stats 0 highTop hδ hδ' hS (angular_cone_small hk₁ hδ.le) ζ hUniform hWrap hAngle
  let e : J→ℕ→BandState 0 highTop := chartEvaluation
  let q : (ℕ→BandState 0 highTop)→BandState 0 highTop := fun p => p 0
  let v : BandState 0 highTop→State := Subtype.val
  have hM : MeasurePreserving v (((ζ : Measure J).map e).map q) (m : Measure State) := by
    refine ⟨measurable_subtype_coe,?_⟩
    have hq : Measurable q := measurable_pi_apply 0
    have he : Measurable e := by
      apply measurable_pi_lambda
      intro i
      have hc : Continuous (fun p : J => (p.1 i).1) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
      exact (hc.eval continuous_snd).measurable
    rw [Measure.map_map measurable_subtype_coe hq,Measure.map_map (measurable_subtype_coe.comp hq) he]
    rfl
  have hErgM : Ergodic F (m : Measure State) :=
    hM.ergodic_of_ergodic_semiconj hMarg hF.measurable (fun _ => rfl)
  have hUpper : ∀ᵐ a ∂(m : Measure State), a∈upperBand := by
    apply (ae_map_iff hx.measurable.aemeasurable (slab_compact 0 highTop).isClosed.measurableSet).2
    exact ae_of_all _ fun t => ((t.1 0).1 t.2).property
  exact ⟨m,hErgM,hUpper,hHor,hAng,
    (reference_height_log_mean P hμ hεB hB (m : Measure State) hUpper hErgM.toMeasurePreserving hHor).2⟩

#print axioms uniform_chart_law_angular_stats
#print axioms reference_ergodic_negative_center_means

end
end BasinCrisis
