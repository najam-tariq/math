import NT.DynamicalSystems.InformationDimension.WindowExpectation

open Set Filter Real MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal

namespace FOY
noncomputable section

theorem finiteAverage_abs_sub_le {f g : ℕ → ℝ} {K : ℝ} (hK : 0≤K)
    (hfg : ∀ i, |f i-g i| ≤ K) (n : ℕ) :
    |finiteAverage f n-finiteAverage g n| ≤ K := by
  by_cases hn : n=0
  · simp [hn,finiteAverage,hK]
  have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [finiteAverage,finiteAverage,← sub_div,← Finset.sum_sub_distrib,abs_div,
    abs_of_pos hn',(div_le_iff₀ hn')]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |f i-g i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ Finset.range n, K := Finset.sum_le_sum (fun i _ => hfg i)
    _ = K*n := by simp [nsmul_eq_mul,mul_comm]

theorem finiteAverage_shift_dist {f : ℕ → ℝ} {K : ℝ} (hK : 0≤K)
    (hf : ∀ i, |f i|≤K) (m n : ℕ) :
    dist (finiteAverage (fun j => f (j+m)) n) (finiteAverage f n) ≤
      (2*(m:ℝ)*K)/(n:ℝ) := by
  let A := ∑ i ∈ Finset.range m, f (n+i)
  let B := ∑ i ∈ Finset.range m, f i
  have hs : (∑ i ∈ Finset.range n, f (i+m)) - (∑ i ∈ Finset.range n, f i) = A-B := by
    have h₁ := Finset.sum_range_add f m n
    have h₂ := Finset.sum_range_add f n m
    rw [add_comm m n,h₂] at h₁
    change _ = (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range n, f (m+i) at h₁
    simp_rw [add_comm m _] at h₁
    linarith only [h₁]
  have hb (j : ℕ) : |∑ i ∈ Finset.range m, f (j+i)| ≤ (m:ℝ)*K :=
    (Finset.abs_sum_le_sum_abs ..).trans (by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range m)
        (f := fun i => |f (j+i)|) (g := fun _ => K) (fun i _ => hf (j+i)))
  have ha : |A| ≤ (m:ℝ)*K := hb n
  have hB : |B| ≤ (m:ℝ)*K := by simpa [B] using hb 0
  rw [Real.dist_eq,finiteAverage,finiteAverage,← sub_div,hs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hd : |A-B| ≤ |A|+|B| := by simpa [sub_eq_add_neg] using abs_add_le A (-B)
  linarith only [hd,ha,hB]

theorem finiteAverage_shift_tendsto_dist {f : ℕ → ℝ} {K : ℝ}
    (hK : 0≤K) (hf : ∀ i, |f i|≤K) (m : ℕ) :
    Tendsto (fun n => dist (finiteAverage (fun j => f (j+m)) n) (finiteAverage f n))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg) (finiteAverage_shift_dist hK hf m)
    (tendsto_natCast_atTop_atTop.const_div_atTop _)

namespace Strips

variable (B : Strips)

def trapClosure : Set (ℝ × ℝ) := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)

theorem trapClosure_compact : IsCompact trapClosure :=
  isCompact_Icc.prod isCompact_Icc

theorem trap_subset_trapClosure : trap ⊆ trapClosure :=
  fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩

theorem chartStep_iterate_mem {z : ℝ × ℝ} (hz : z ∈ trap) (n : ℕ) :
    (B.chartStep^[n]) z ∈ trap := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact B.chartStep_mem ih

theorem truncatedPoint_mem (m : ℕ) (z : Address × ℝ) (_hz : z.2 ∈ Ico (0:ℝ) 1) :
    B.truncatedPoint m z ∈ trap := by
  exact ⟨B.mapWord_normalized (by simp) _,B.param.phaseWordMap_mem _ (by simp)⟩

theorem truncatedPoint_error (m : ℕ) (z : Address × ℝ) (hz : z.2 ∈ Ico (0:ℝ) 1) :
    dist (B.addressPhasePoint z) (B.truncatedPoint m z) ≤
      max (B.ratio^m) (B.param.phaseRatio^m) := by
  rw [Prod.dist_eq]
  exact max_le
    (by simpa [Real.dist_eq,addressPhasePoint,truncatedPoint,pairRepresentative] using
      (B.stable_prefix_error z.1 m).trans (le_max_left (B.ratio^m) (B.param.phaseRatio^m)))
    (by simpa [Real.dist_eq,addressPhasePoint,truncatedPoint,pairRepresentative] using
      (B.param.phase_prefix_error hz m).trans (le_max_right (B.ratio^m) (B.param.phaseRatio^m)))

theorem actual_orbit_window_error {x θ : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hθ : θ ∈ Ico (0:ℝ) 1) (m n : ℕ) :
    dist ((B.chartStep^[n+m]) (x,θ))
      (B.windowRepresentative m (prefixWord (m+m) (tailAddress n (B.param.phaseAddress θ)))) ≤
      B.ratio^m + max (B.ratio^m) (B.param.phaseRatio^m) := by
  let a : Address := fun _ => false
  let u := (x,θ)
  let v := (B.stableCode a,θ)
  have hs := B.chartStep_shadowing (u := u) (v := v) rfl (n+m)
  have hv := B.stableCode_mem a
  have hd : |x-B.stableCode a|≤1 := abs_le.mpr
    ⟨by linarith only [hx.1,hv.2],by linarith only [hx.2,hv.1]⟩
  have he : dist ((B.chartStep^[n+m]) u) ((B.chartStep^[n+m]) v) ≤ B.ratio^m := by
    rw [Prod.dist_eq,max_le_iff]
    constructor
    · change |((B.chartStep^[n+m]) u).1-((B.chartStep^[n+m]) v).1| ≤ _
      apply hs.2.trans ((mul_le_of_le_one_right (pow_nonneg B.ratio_pos.le _) hd).trans ?_)
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg B.ratio_pos.le _)
        (pow_le_one₀ B.ratio_pos.le B.ratio_lt_one.le)
    · rw [hs.1,dist_self]
      exact pow_nonneg B.ratio_pos.le _
  exact (dist_triangle _ ((B.chartStep^[n+m]) v) _).trans
    (add_le_add he (B.orbit_window_error a hθ m n))

theorem orbitUniformError_tendsto :
    Tendsto (fun m : ℕ => B.ratio^m+max (B.ratio^m) (B.param.phaseRatio^m)) atTop (𝓝 0) := by
  have f := tendsto_pow_atTop_nhds_zero_of_lt_one B.ratio_pos.le B.ratio_lt_one
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one B.param.phaseRatio_pos.le B.param.phaseRatio_lt_one
  simpa using f.add (f.max g)

theorem chartMeasure_phase_ae : ∀ᵐ z ∂B.chartLaw, z.2 ∈ Ico (0:ℝ) 1 :=
  (measurePreserving_snd (μ := B.param.addressLaw) (ν := phaseLaw)).quasiMeasurePreserving.ae
    ae_phaseLaw

theorem addressPhasePoint_mem {z : Address × ℝ} (hz : z.2 ∈ Ico (0:ℝ) 1) :
    B.addressPhasePoint z ∈ trap := ⟨B.stableCode_mem _,hz⟩

theorem addressPhasePoint_measurable : Measurable B.addressPhasePoint :=
  (B.stableCode_measurable.comp measurable_fst).prodMk measurable_snd

theorem truncated_readout_measurable (m : ℕ) (F : ℝ × ℝ → ℝ) :
    Measurable (fun z => F (B.truncatedPoint m z)) := by
  classical
  simp_rw [B.truncated_readout_sum m F]
  exact Finset.measurable_sum _ (fun uv _ => measurable_const.indicator (B.pairCylinder_measurable uv))

/-- Basin in the chart: for almost every angular start and every stable
start in the trapping interval, all continuous real observables converge
in time average to the coded stable-times-phase expectation. -/
theorem physical_chart_basin :
    ∀ᵐ θ ∂phaseLaw, ∀ x ∈ Icc (0:ℝ) 1, ∀ F : ℝ × ℝ → ℝ, Continuous F →
      Tendsto (finiteAverage (fun n => F ((B.chartStep^[n]) (x,θ)))) atTop
        (𝓝 (∫ z, F (B.addressPhasePoint z) ∂B.chartLaw)) := by
  filter_upwards [B.param.phase_word_frequency,ae_phaseLaw] with θ hfθ hθ x hx F hF
  have hU := Metric.uniformContinuousOn_iff_le.mp
    (trapClosure_compact.uniformContinuousOn_of_continuous hF.continuousOn)
  obtain ⟨M,hM⟩ := (trapClosure_compact.image hF.norm).bddAbove
  have hb (z : ℝ × ℝ) (hz : z ∈ trap) : |F z| ≤ M := by
    have hh := hM (show ‖F z‖ ∈ (fun y => ‖F y‖) '' trapClosure from
      ⟨z,trap_subset_trapClosure hz,rfl⟩)
    simpa only [Real.norm_eq_abs] using hh
  have hM₀ : 0≤M := (abs_nonneg _).trans (hb (x,θ) ⟨hx,hθ⟩)
  let f (n : ℕ) := F ((B.chartStep^[n]) (x,θ))
  let target : ℝ := ∫ z, F (B.addressPhasePoint z) ∂B.chartLaw
  change Tendsto (finiteAverage f) atTop (𝓝 target)
  have hfb (n : ℕ) : |f n|≤M := hb _ (B.chartStep_iterate_mem ⟨hx,hθ⟩ n)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε₄ : 0<ε/4 := by positivity
  obtain ⟨δ,hδ,huniform⟩ := hU (ε/4) hε₄
  obtain ⟨m,hm⟩ := (B.orbitUniformError_tendsto.eventually (gt_mem_nhds hδ)).exists
  have hm' : B.ratio^m+max (B.ratio^m) (B.param.phaseRatio^m) < δ := hm
  let g (n : ℕ) := F (B.windowRepresentative m
    (prefixWord (m+m) (tailAddress n (B.param.phaseAddress θ))))
  let I := ∫ z, F (B.truncatedPoint m z) ∂B.chartLaw
  have hg : Tendsto (finiteAverage g) atTop (𝓝 I) := by
    change Tendsto (finiteAverage g) atTop (𝓝 (∫ z, F (B.truncatedPoint m z) ∂B.chartLaw))
    rw [← B.window_expectation m F]
    exact prefixReadout_time_average hfθ (m+m) (fun w => F (B.windowRepresentative m w))
  have htr : ∀ᵐ z ∂B.chartLaw, |F (B.truncatedPoint m z)-F (B.addressPhasePoint z)| ≤ ε/4 := by
    filter_upwards [B.chartMeasure_phase_ae] with z hz
    rw [← Real.dist_eq,dist_comm]
    have hd := B.truncatedPoint_error m z hz
    have hnn : 0≤B.ratio^m := pow_nonneg B.ratio_pos.le _
    exact huniform _ (trap_subset_trapClosure (B.addressPhasePoint_mem hz)) _
      (trap_subset_trapClosure (B.truncatedPoint_mem m z hz))
      (hd.trans ((le_add_of_nonneg_left hnn).trans hm'.le))
  have fi : Integrable (fun z => F (B.addressPhasePoint z)) B.chartLaw := by
    apply (integrable_const M).mono' ((hF.measurable.comp
      B.addressPhasePoint_measurable).aestronglyMeasurable)
    filter_upwards [B.chartMeasure_phase_ae] with z hz
    simpa [Real.norm_eq_abs] using hb _ (B.addressPhasePoint_mem hz)
  have gi : Integrable (fun z => F (B.truncatedPoint m z)) B.chartLaw := by
    apply (integrable_const M).mono' (B.truncated_readout_measurable m F).aestronglyMeasurable
    filter_upwards [B.chartMeasure_phase_ae] with z hz
    simpa [Real.norm_eq_abs] using hb _ (B.truncatedPoint_mem m z hz)
  have hI : dist I target ≤ ε/4 := by
    change |I-target| ≤ _
    rw [show I-target=(∫ z, F (B.truncatedPoint m z)-F (B.addressPhasePoint z) ∂B.chartLaw) from
      (integral_sub gi fi).symm]
    apply abs_integral_le_integral_abs.trans
    have hi := integral_mono_ae (gi.sub fi).abs (integrable_const (ε/4)) htr
    simpa [integral_const,probReal_univ] using hi
  have hfgn (n : ℕ) : |f (n+m)-g n| ≤ ε/4 := by
    rw [← Real.dist_eq]
    exact huniform _ (trap_subset_trapClosure (B.chartStep_iterate_mem ⟨hx,hθ⟩ _)) _
      (trap_subset_trapClosure (B.windowRepresentative_mem _ _))
      ((B.actual_orbit_window_error hx hθ m n).trans hm'.le)
  have he1 : ∀ᶠ n in atTop, dist (finiteAverage (fun j => f (j+m)) n) (finiteAverage f n) < ε/4 :=
    (finiteAverage_shift_tendsto_dist hM₀ hfb m).eventually (gt_mem_nhds hε₄)
  have he2 : ∀ᶠ n in atTop, dist (finiteAverage g n) I < ε/4 :=
    Metric.tendsto_atTop.mp hg _ hε₄ |>.elim (fun N hN => eventually_atTop.mpr ⟨N,hN⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he1.and he2)
  refine ⟨N, fun n hn => ?_⟩
  have hd1 := (hN n hn).1
  have hd2 := (hN n hn).2
  have hd3 := finiteAverage_abs_sub_le hε₄.le hfgn n
  let a := finiteAverage (fun j => f (j+m)) n
  let b := finiteAverage g n
  have hh₁ : dist (finiteAverage f n) a < ε/4 := by
    rw [dist_comm]
    exact hd1
  have hh₂ : dist a b ≤ ε/4 := hd3
  have hh₃ := dist_triangle (finiteAverage f n) a target
  have hh₄ := dist_triangle a b target
  have hh₅ := dist_triangle b I target
  linarith only [hh₁,hh₂,hh₃,hh₄,hh₅,hd2,hI]

#print axioms Strips.physical_chart_basin

end Strips
end
end FOY
