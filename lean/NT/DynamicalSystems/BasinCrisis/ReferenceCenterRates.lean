import NT.DynamicalSystems.BasinCrisis.ReferenceCenterLaw
import NT.DynamicalSystems.BasinCrisis.PlaqueBirkhoff

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

theorem ergodic_bounded_plaque_average {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {F : X→X} (hF : Ergodic F m)
    {g : X→ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ p, |g p|≤M) :
    ∀ᵐ p ∂m, Tendsto (fun n => birkhoffAverage ℝ F g n p) atTop (𝓝 (∫ p, g p ∂m)) := by
  let U := plaqueUpperAverage F g
  have hUm : Measurable U := Measurable.limsup (measurable_real_birkhoffAverage hF.measurable hg)
  have hUI : U ∘ F=U := funext (birkhoffAverage_limsup_shift F hM)
  obtain ⟨c,hc⟩ := hF.toPreErgodic.ae_eq_const_of_ae_eq_comp hUm hUI
  have hu := integral_plaqueUpperAverage_le hF.toMeasurePreserving hg hM
  have hnM (x : X) : |-g x|≤M := by simpa only [abs_neg] using hM x
  have hn := integral_plaqueUpperAverage_le hF.toMeasurePreserving hg.neg hnM
  have ht := plaque_birkhoff_ae_tendsto hF.toMeasurePreserving hg hM
  have hc' : (∫ p, U p ∂m)=c := by simpa using integral_congr_ae hc
  have hn' : (∫ p, plaqueUpperAverage F (fun p => -g p) p ∂m) = -c := by
    apply integral_eq_const
    filter_upwards [ht,hc] with p hh hp
    have hh' := hh.neg
    simp only [plaqueUpperAverage,real_birkhoffAverage_neg]
    exact hh'.limsup_eq.trans (congrArg Neg.neg hp)
  rw [hc'] at hu
  rw [hn',integral_neg] at hn
  have he : c=∫ p, g p ∂m := by linarith only [hu,hn]
  filter_upwards [ht,hc] with p hh hp
  change Tendsto _ atTop (𝓝 (U p)) at hh
  rwa [hp,he] at hh

def referenceAngularLog (δ : ℝ) (p : State) : ℝ :=
  log (physicalAngularMultiplier δ p)

def referenceHeightMultiplier (ε : ℝ) (p : State) : ℝ :=
  1-ε*deriv radial p.2.2

def upperClamp (z : ℝ) : ℝ := max 0 (min z highTop)

def clippedHeightLog (ε : ℝ) (p : State) : ℝ :=
  log (1-ε*deriv radial (upperClamp p.2.2))

theorem upperClamp_mem (z : ℝ) : upperClamp z∈Icc 0 highTop :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem upperClamp_eq_self {z : ℝ} (hz : z∈Icc 0 highTop) : upperClamp z=z := by
  rw [upperClamp,min_eq_left hz.2,max_eq_right hz.1]

theorem reference_angular_multiplier_bounds {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    (p : State) : 3/4≤physicalAngularMultiplier δ p ∧ physicalAngularMultiplier δ p≤5/4 := by
  obtain ⟨a,ha : (a:Circle)=p.1⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨b,hb : (b:Circle)=p.2.1⟩ := QuotientAddGroup.mk_surjective p.2.1
  have hP : liftProjection (a,b,p.2.2)=p := Prod.ext ha (Prod.ext hb rfl)
  rw [←hP,physicalAngularMultiplier_liftProjection]
  refine ⟨angularMultiplier_ge hδ hδ' _ _,?_⟩
  have h := mul_le_mul_of_nonneg_left (le_abs_self (angularSignal b a) |>.trans (angularSignal_bound b a)) hδ
  unfold angularMultiplier
  linarith only [h,hδ']

theorem referenceAngularLog_bounded {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) :
    ∃ M : ℝ, ∀ p, |referenceAngularLog δ p|≤M := by
  refine ⟨max (-(log (3/4:ℝ))) (log (5/4:ℝ)),fun p => ?_⟩
  obtain ⟨hl,hu⟩ := reference_angular_multiplier_bounds hδ hδ' p
  have hp : 0 < physicalAngularMultiplier δ p := (by norm_num : (0:ℝ)<3/4).trans_le hl
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa only [neg_neg] using log_le_log (by norm_num) hl),
    (log_le_log hp hu).trans (le_max_right _ _)⟩

theorem clippedHeightLog_continuous_bounded {ε B : ℝ} (hε : 0≤ε) (hεB : ε*B<1)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) :
    Continuous (clippedHeightLog ε) ∧ ∃ M : ℝ, ∀ p, |clippedHeightLog ε p|≤M := by
  let f (t : ℝ) := 1-ε*deriv radial t
  have hf : Continuous f := continuous_const.sub
    (continuous_const.mul ((radial_contDiff 1).continuous_deriv (by norm_num)))
  have hp (t : ℝ) (ht : t∈Icc 0 highTop) : 0 < f t := (heightDerivative_on_upper hε hεB hB ht).1
  have hCl : Continuous upperClamp := continuous_const.max (continuous_id.min continuous_const)
  have hcLift : Continuous (fun p : State => f (upperClamp p.2.2)) :=
    hf.comp (hCl.comp (continuous_snd.comp continuous_snd))
  refine ⟨hcLift.log (fun p => (hp _ (upperClamp_mem _)).ne'),?_⟩
  have hc : ContinuousOn (fun z => log (f z)) (Icc 0 highTop) :=
    hf.continuousOn.log (fun z hz => (hp z hz).ne')
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨M,fun p => by simpa only [Real.norm_eq_abs] using hM _ (upperClamp_mem p.2.2)⟩

def referenceMultiplierProduct (F : State→State) (g : State→ℝ) (n : ℕ) (p : State) : ℝ :=
  ∏ i ∈ Finset.range n, g ((F^[i]) p)

theorem log_referenceMultiplierProduct_eq_average (F : State→State) (g : State→ℝ)
    (p : State) (hpos : ∀ i, 0 < g ((F^[i]) p)) (n : ℕ) :
    Real.log (referenceMultiplierProduct F g n p)/(n:ℝ) =
      birkhoffAverage ℝ F (fun x => log (g x)) n p := by
  unfold referenceMultiplierProduct
  rw [Real.log_prod (fun i _ => (hpos i).ne'),real_birkhoffAverage_eq_div]
  rfl

/-- The reference center factors have almost-sure scalar
logarithmic rates bounded strictly below zero on an ergodic
upper-band law with the two checked means. -/
theorem reference_center_scalar_rates {k : ℕ} {δ ν ε η μ B : ℝ}
    (hδ : 0 < δ) (hδ' : δ≤1/8) (hε : 0≤ε) (hεB : ε*B<1)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B)
    (m : ProbabilityMeasure State)
    (hErg : Ergodic (reference k δ ν ε η μ) (m : Measure State))
    (hUpper : ∀ᵐ p ∂(m : Measure State), p∈upperBand)
    (hAng : (∫ p, referenceAngularLog δ p ∂(m : Measure State))≤-δ^2/16)
    (hHei : (∫ p, log (referenceHeightMultiplier ε p) ∂(m : Measure State))≤-(ε^2*η)) :
    let F := reference k δ ν ε η μ
    ∀ᵐ p ∂(m : Measure State), ∃ lθ lz : ℝ,
      lθ≤-δ^2/16 ∧ lz≤-(ε^2*η) ∧
      Tendsto (fun n => log (referenceMultiplierProduct F (physicalAngularMultiplier δ) n p)/(n:ℝ))
        atTop (𝓝 lθ) ∧
      Tendsto (fun n => log (referenceMultiplierProduct F (referenceHeightMultiplier ε) n p)/(n:ℝ))
        atTop (𝓝 lz) := by
  let F := reference k δ ν ε η μ
  obtain ⟨Mθ,hMθ⟩ := referenceAngularLog_bounded hδ.le hδ'
  obtain ⟨hC,Mz,hMz⟩ := clippedHeightLog_continuous_bounded hε hεB hB
  have hA := ergodic_bounded_plaque_average hErg (physical_angular_log_continuous hδ.le hδ').measurable hMθ
  have hZ := ergodic_bounded_plaque_average hErg hC.measurable hMz
  have hHeight (p : State) (hp : p∈upperBand) :
      clippedHeightLog ε p=log (referenceHeightMultiplier ε p) := by
    rw [clippedHeightLog,upperClamp_eq_self hp]
    rfl
  have hMeanZ : (∫ p, clippedHeightLog ε p ∂(m : Measure State))=
      ∫ p, log (referenceHeightMultiplier ε p) ∂(m : Measure State) :=
    integral_congr_ae (hUpper.mono (fun {p} hp => hHeight p hp))
  have hEach (i : ℕ) : ∀ᵐ p ∂(m : Measure State), (F^[i]) p∈upperBand := by
    have hMP := hErg.toMeasurePreserving.iterate i
    have he := Measure.tendsto_ae_map (μ:=(m : Measure State)) hMP.measurable.aemeasurable
    rw [hMP.map_eq] at he
    exact he.eventually hUpper
  filter_upwards [hA,hZ,ae_all_iff.mpr hEach] with p hpθ hpz hOrbit
  refine ⟨_,_,hAng,hHei,?_,?_⟩
  · have hpos (i : ℕ) : 0 < physicalAngularMultiplier δ ((F^[i]) p) :=
      (by norm_num : (0:ℝ)<3/4).trans_le (reference_angular_multiplier_bounds hδ.le hδ' _).1
    change Tendsto _ atTop (𝓝 (∫ t, referenceAngularLog δ t ∂(m : Measure State))) at hpθ
    exact hpθ.congr' (Eventually.of_forall fun n =>
      (log_referenceMultiplierProduct_eq_average F (physicalAngularMultiplier δ) p hpos n).symm)
  · have hpos (i : ℕ) : 0 < referenceHeightMultiplier ε ((F^[i]) p) :=
      (heightDerivative_on_upper hε hεB hB (hOrbit i)).1
    rw [hMeanZ] at hpz
    have hEq (n : ℕ) : birkhoffAverage ℝ F (clippedHeightLog ε) n p=
      birkhoffAverage ℝ F (fun t => log (referenceHeightMultiplier ε t)) n p := by
      unfold birkhoffAverage birkhoffSum
      congr 1
      exact Finset.sum_congr rfl (fun i _ => hHeight _ (hOrbit i))
    exact hpz.congr' (Eventually.of_forall fun n =>
      (hEq n).trans (log_referenceMultiplierProduct_eq_average F (referenceHeightMultiplier ε) p hpos n).symm)

#print axioms ergodic_bounded_plaque_average
#print axioms reference_center_scalar_rates

end
end BasinCrisis
