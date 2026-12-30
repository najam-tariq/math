import NT.DynamicalSystems.BasinCrisis.MovingPlaqueLimit
import NT.DynamicalSystems.BasinCrisis.CenterBlockProducts
import NT.DynamicalSystems.BasinCrisis.ReferenceBlockContraction

namespace BasinCrisis

open Set Function Filter Real MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

abbrev UpperBandState := BandState 0 highTop
abbrev UpperBandCharts := HistoryCharts UpperBandState×PlaqueInterval
abbrev CenterField := C(UpperBandState,(ℝ×ℝ)→L[ℝ] (ℝ×ℝ))

private theorem centerDiagonal_comp (a b c d : ℝ) :
    (centerDiagonal a b).comp (centerDiagonal c d)=centerDiagonal (a*c) (b*d) := by
  apply ContinuousLinearMap.ext
  intro v
  change (a*(c*v.1),b*(d*v.2))=((a*c)*v.1,(b*d)*v.2)
  rw [mul_assoc,mul_assoc]

theorem reference_center_blockLog_eq
    {k : ℕ} {δ ν ε η μ B r : ℝ}
    (hδ : 0≤δ) (hδ' : δ≤1/8) (hε : 0≤ε)
    (hr : 0 < r) (hrθ : r≤3/4) (hrz : r≤1-ε*B)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B)
    (hIn : MapsTo (reference k δ ν ε η μ) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (A₀ : CenterField)
    (hA₀ : ∀ x, A₀ x=centerDiagonal (physicalAngularMultiplier δ x.val) (referenceHeightMultiplier ε x.val))
    (n : ℕ) (p : UpperBandState) :
    centerBlockLog r (bandDynamics (reference k δ ν ε η μ) 0 highTop hIn) A₀ n p =
      referenceBlockCost (reference k δ ν ε η μ) δ ε n p.val := by
  let F := reference k δ ν ε η μ
  let G := bandDynamics F 0 highTop hIn
  let a (n : ℕ) := referenceMultiplierProduct F (physicalAngularMultiplier δ) n p.val
  let b (n : ℕ) := referenceMultiplierProduct F (referenceHeightMultiplier ε) n p.val
  have hProj : Semiconj (Subtype.val : UpperBandState→State) G F := fun _ => rfl
  have hD (n : ℕ) : centerBlockProduct G A₀ n p=centerDiagonal (a n) (b n) := by
    induction n with
    | zero =>
      simp only [centerBlockProduct,a,b,referenceMultiplierProduct,Finset.range_zero,Finset.prod_empty]
      apply ContinuousLinearMap.ext
      intro z
      change z=((1:ℝ)*z.1, (1:ℝ)*z.2)
      simp
    | succ n ih =>
      change (A₀ ((G^[n]) p)).comp (centerBlockProduct G A₀ n p) =
      centerDiagonal (a (n+1)) (b (n+1))
      rw [ih,hA₀,hProj.iterate_right,centerDiagonal_comp]
      simp only [a,b,referenceMultiplierProduct,Finset.prod_range_succ,mul_comm]
  have hOrbit (i : ℕ) : (F^[i]) p.val∈upperBand := by
    change (F^[i]) p.val∈physicalWindow 0 highTop
    rw [←hProj.iterate_right i]
    exact ((G^[i]) p).property
  have ha (i : ℕ) : r≤physicalAngularMultiplier δ ((F^[i]) p.val) :=
    hrθ.trans (reference_angular_multiplier_bounds hδ hδ' _).1
  have hb (i : ℕ) : r≤referenceHeightMultiplier ε ((F^[i]) p.val) := by
    let z := ((F^[i]) p.val).2.2
    have hz : z∈Icc 0 highTop := hOrbit i
    have hz' : z∈Icc (-2:ℝ) 2 := ⟨by linarith only [hz.1],hz.2.trans (by norm_num)⟩
    have H := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB z hz')) hε
    change r≤1-ε*deriv radial z
    linarith only [hrz,H]
  have hpa : 0 < a n :=
    Finset.prod_pos (fun i _ => hr.trans_le (ha i))
  have hpb : 0 < b n :=
    Finset.prod_pos (fun i _ => hr.trans_le (hb i))
  have hpa' : r^n≤a n := by
    simpa only [Finset.prod_const,Finset.card_range] using
      (Finset.prod_le_prod (f:=fun _ : ℕ => r) (g:=fun i => physicalAngularMultiplier δ ((F^[i]) p.val))
        (s:=Finset.range n) (fun _ _ => hr.le) (fun i _ => ha i))
  have hzLog (m : ℕ) : birkhoffAverage ℝ F (clippedHeightLog ε) m p.val=
      birkhoffAverage ℝ F (fun p => log (referenceHeightMultiplier ε p)) m p.val := by
    unfold birkhoffAverage birkhoffSum
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((F^[i]) p.val).2.2∈Icc 0 highTop := hOrbit i
    rw [clippedHeightLog,upperClamp_eq_self hi]
    rfl
  have hθ := log_referenceMultiplierProduct_eq_average F (physicalAngularMultiplier δ) p.val
    (fun i => hr.trans_le (ha i)) n
  have hh := log_referenceMultiplierProduct_eq_average F (referenceHeightMultiplier ε) p.val
    (fun i => hr.trans_le (hb i)) n
  change centerBlockLog r G A₀ n p=referenceBlockCost F δ ε n p.val
  unfold centerBlockLog referenceBlockCost referenceAngularLog
  rw [hD,centerDiagonal_norm,abs_of_pos hpa,abs_of_pos hpb,
    max_eq_right (hpa'.trans (le_max_left _ _)),hzLog,←hθ,←hh]
  change log (max (a n) (b n))/(n:ℝ)=max (log (a n)/(n:ℝ)) (log (b n)/(n:ℝ))
  rcases le_total (a n) (b n) with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right (log_le_log hpa h) (by positivity))]
  · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right (log_le_log hpb h) (by positivity))]

set_option maxHeartbeats 1800000 in
/-- In any admissible sequence approaching reference, some
fixed center block has strictly negative mean along a
subsequence. The reference law is extracted from the actual
chart laws; it is not chosen in advance. -/
theorem coupled_center_negative_block_subsequence
    {k : ℕ} {δ ν ε η μ ρ B S Λ r : ℝ}
    (hδ : 0 < δ) (hδ' : δ≤1/8) (P : GoodParameters ε η ρ) (hμ : μ≤0)
    (hεB : ε*B<1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B)
    (hS : 0≤S) (hSmall : S≤δ/320) (hΛ : 1 < Λ)
    (hr : 0 < r) (hrθ : r≤3/4) (hrz : r≤1-ε*B)
    (hIn : MapsTo (reference k δ ν ε η μ) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (Fs : ℕ→C(UpperBandState,UpperBandState))
    (hF : Tendsto Fs atTop (𝓝 ⟨bandDynamics (reference k δ ν ε η μ) 0 highTop hIn,
      bandDynamics_cont _ (reference_continuous k δ ν ε η μ) 0 highTop hIn⟩))
    (As : ℕ→CenterField) (A₀ : CenterField) (hA : Tendsto As atTop (𝓝 A₀))
    (hA₀ : ∀ x, A₀ x=centerDiagonal (physicalAngularMultiplier δ x.val) (referenceHeightMultiplier ε x.val))
    (ζs : ℕ→ProbabilityMeasure UpperBandCharts)
    (hInv : ∀ j, let m := (ζs j : Measure UpperBandCharts).map chartEvaluation
      MeasurePreserving (appendPresent (Fs j)) m m)
    (hWrap : ∀ j, (ζs j : Measure UpperBandCharts) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal 0 highTop))ᶜ)=0)
    (hAng : ∀ j, (ζs j : Measure UpperBandCharts) ((Prod.fst ⁻¹' chartAngleBound 0 highTop S)ᶜ)=0)
    (hGood : ∀ i j, (ζs j : Measure UpperBandCharts) ((Prod.fst ⁻¹' chartGoodAt (Fs j) Λ i)ᶜ)=0)
    (Cs : ℕ→ℝ≥0) (hCs : Tendsto Cs atTop (𝓝 1))
    (hDens : ∀ j, (ζs j : Measure UpperBandCharts) ≤ (Cs j : ℝ≥0∞) •
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζs j : Measure UpperBandCharts)) :
    ∃ n : ℕ, 0 < n ∧ ∃ φ : ℕ→ℕ, StrictMono φ ∧
      ∀ᶠ j in atTop, (∫ u, centerBlockLog r (Fs (φ j)) (As (φ j)) n ((u.1 0).1 u.2)
        ∂(ζs (φ j) : Measure UpperBandCharts)) < -(min (δ^2/16) (ε^2*η))/2 := by
  letI : CompactSpace (BandState 0 highTop) :=
    isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop) from slab_compact 0 highTop)
  letI : CompactSpace (HistoryCharts UpperBandState) :=
    inferInstanceAs (CompactSpace (ℕ → UnitLipPlaque PlaqueInterval (BandState 0 highTop)))
  letI : CompactSpace UpperBandCharts := inferInstanceAs (CompactSpace (HistoryCharts UpperBandState × PlaqueInterval))
  letI : MetricSpace (HistoryCharts UpperBandState) := TopologicalSpace.metrizableSpaceMetric _
  let X := UpperBandState
  letI : CompactSpace X := inferInstanceAs (CompactSpace UpperBandState)
  letI : SecondCountableTopology X := inferInstance
  let F₀ : C(X,X) := ⟨bandDynamics (reference k δ ν ε η μ) 0 highTop hIn,
    bandDynamics_cont _ (reference_continuous k δ ν ε η μ) 0 highTop hIn⟩
  let e : UpperBandCharts→ℕ→X := chartEvaluation
  have he : Continuous e := chartEvaluation_continuous
  let p : UpperBandCharts→X := fun u => (u.1 0).1 u.2
  have hp : Continuous p := (continuous_apply 0).comp he
  obtain ⟨ζ,φ,hφ,hζ⟩ := CompactSpace.tendsto_subseq ζs
  have hφ' := hφ.tendsto_atTop
  have hζ' : Tendsto (fun j => ζs (φ j)) atTop (𝓝 ζ) := hζ
  have hU := weak_joint_limit_uniform_of_upper hζ' unitPlaqueLength (hCs.comp hφ')
    (Eventually.of_forall fun j => hDens (φ j))
  have hW := weak_full_closed hζ' ((chartWrapSet_closed (bandHorizontal_cont 0 highTop)).preimage continuous_fst)
    (Eventually.of_forall fun j => hWrap (φ j))
  have hAng' := weak_full_closed hζ' ((chartAngleBound_closed 0 highTop S).preimage continuous_fst)
    (Eventually.of_forall fun j => hAng (φ j))
  have hGood' (i : ℕ) := weak_moving_chart_goodAt (hF.comp hφ') hζ' Λ i
    (Eventually.of_forall fun j => hGood i (φ j))
  have hInv' := weak_limit_preserves_history_shift (hF.comp hφ')
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hζ' he)
    (Eventually.of_forall fun j => hInv (φ j))
  have hNeg :=
    reference_limit_law_negative_block hδ hδ' P hμ hεB hB hS hSmall hΛ hIn ζ hInv' hW hAng' hGood' hU
  obtain ⟨n,hn,hm⟩ := (hNeg.and (eventually_gt_atTop (0:ℕ))).exists
  have hm' := centerBlock_integral_varying (hF.comp hφ') (hA.comp hφ')
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hζ' hp) hr n
  have href : (∫ x, centerBlockLog r F₀ A₀ n x ∂((ζ : Measure UpperBandCharts).map p)) <
      -(min (δ^2/16) (ε^2*η))/2 := by
    have hC := centerBlockLog_continuous_in_point F₀ A₀ hr n
    rw [integral_map hp.measurable.aemeasurable hC.aestronglyMeasurable]
    have hEq (u : UpperBandCharts) : centerBlockLog r F₀ A₀ n (p u) =
        referenceBlockCost (reference k δ ν ε η μ) δ ε n (stateAtChart 0 highTop u) :=
      reference_center_blockLog_eq hδ.le hδ' P.positive_step.le hr hrθ hrz hB hIn A₀ hA₀ n (p u)
    simp_rw [hEq]
    have H := integral_map (μ:=(ζ : Measure UpperBandCharts))
      (stateAtChart_continuous 0 highTop).measurable.aemeasurable
      (f:=referenceBlockCost (reference k δ ν ε η μ) δ ε n)
      (referenceBlockCost_continuous (reference_continuous k δ ν ε η μ) hδ.le hδ'
        P.positive_step.le hεB hB n).aestronglyMeasurable
    rw [H] at hn
    exact hn
  refine ⟨n,hm,φ,hφ,?_⟩
  filter_upwards [hm'.eventually (gt_mem_nhds href)] with j hj
  have hc := centerBlockLog_continuous_in_point (Fs (φ j)) (As (φ j)) hr n
  simp only [Function.comp_apply,ProbabilityMeasure.toMeasure_map] at hj
  rwa [integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable] at hj

#print axioms reference_center_blockLog_eq
#print axioms coupled_center_negative_block_subsequence

end
end BasinCrisis
