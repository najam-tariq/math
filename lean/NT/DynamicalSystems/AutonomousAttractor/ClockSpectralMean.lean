import NT.DynamicalSystems.AutonomousAttractor.ClockDenominators

namespace AutonomousStrange

open Filter Set Function MeasureTheory
open scoped BigOperators Topology ENNReal
noncomputable section

theorem continuous_cosineRoof {q : ℕ → ℕ} (hq : StrictMono q) (c : ℝ) :
    Continuous (cosineRoof q c) := by
  unfold cosineRoof
  apply continuous_const.add
  apply continuous_const.mul
  refine continuous_tsum (u := clockWeight q) (fun i => ?_) (weight_summable hq) ?_
  · fun_prop
  · intro i x
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i)]
    exact mul_le_of_le_one_right (weight_pos q i).le (Real.abs_cos_le_one _)

theorem continuous_roofSum {q : ℕ → ℕ} (hq : StrictMono q) (β c : ℝ) (N : ℕ) :
    Continuous (roofSum q β c N) := by
  unfold roofSum
  apply continuous_finset_sum _
  intro l _
  exact (continuous_cosineRoof hq c).comp (continuous_id.add continuous_const)

theorem cosineClockProfile_periodic (A : ℝ) : Periodic (cosineClockProfile A) 1 := by
  intro x
  unfold cosineClockProfile
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi]

/-- A positive integer winding of the cosine does not change its mean. -/
theorem cosineClockProfile_mean_nat (A : ℝ) (q : ℕ) (hq : 0<q) :
    (∫ x in clockInterval, cosineClockProfile A ((q:ℝ)*x)) =
      ∫ x in clockInterval, cosineClockProfile A x := by
  have hc : Continuous (cosineClockProfile A) := by unfold cosineClockProfile; fun_prop
  have hperiod := (cosineClockProfile_periodic A).intervalIntegral_add_zsmul_eq (q:ℤ) 0
    (fun a b => hc.intervalIntegrable a b)
  simp only [zero_add,zsmul_one,Int.cast_natCast] at hperiod
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [clockInterval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_mul_left _ hq',mul_zero,mul_one,hperiod,
    ← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast,smul_smul,inv_mul_cancel₀ hq',one_smul]

namespace ClockDenominators

def returnMean (d : ClockDenominators) (c freq : ℝ) (j : ℕ) : ℂ :=
  ∫ x in clockInterval, clockCharacter (freq * roofSum d.q d.beta c (d.returns j) x)

/-- The actual sequence of oscillatory return integrals has modulus
converging to the Bessel-type cosine mean. The diverging constant phase
of the return sum is retained and cancels only after taking the norm. -/
theorem returnMean_norm_tendsto (d : ClockDenominators) (c freq : ℝ) :
    Tendsto (fun j => ‖d.returnMean c freq j‖) atTop
      (𝓝 ‖∫ x in clockInterval, cosineClockProfile (2*Real.pi*freq*c) x‖) := by
  obtain ⟨E,hE,hProfile⟩ := d.uniform_cosine_profile c
  let A := 2*Real.pi*freq*c
  let M := ∫ x in clockInterval, cosineClockProfile A x
  let f (j : ℕ) (x : ℝ) := clockCharacter (freq*roofSum d.q d.beta c (d.returns j) x)
  let g (j : ℕ) (x : ℝ) :=
    clockCharacter (freq*(d.returns j:ℝ)) * cosineClockProfile A ((d.q j:ℝ)*x)
  have hc : Continuous (cosineClockProfile A) := by unfold cosineClockProfile; fun_prop
  have hcchar : Continuous clockCharacter := by unfold clockCharacter; fun_prop
  have hF (j : ℕ) : IntegrableOn (f j) clockInterval :=
    (hcchar.comp (continuous_const.mul
      (continuous_roofSum d.strict d.beta c (d.returns j)))).continuousOn.integrableOn_compact
        isCompact_Icc
  have hG (j : ℕ) : IntegrableOn (g j) clockInterval :=
    (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmean (j : ℕ) : ‖∫ x in clockInterval, g j x‖=‖M‖ := by
    have hmul := integral_const_mul (μ := volume.restrict clockInterval)
      (clockCharacter (freq*(d.returns j:ℝ))) (fun x => cosineClockProfile A ((d.q j:ℝ)*x))
    calc
      _ = ‖clockCharacter (freq*(d.returns j:ℝ)) *
          (∫ x in clockInterval, cosineClockProfile A ((d.q j:ℝ)*x))‖ :=
        congrArg (fun z : ℂ => ‖z‖) hmul
      _ = _ := by rw [cosineClockProfile_mean_nat A (d.q j) (d.pos j),norm_mul,
        clockCharacter_norm,one_mul]
  have hGform (j : ℕ) (x : ℝ) : g j x =
      clockCharacter (freq*((d.returns j:ℝ)+c*Real.cos (2*Real.pi*((d.q j:ℝ)*x)))) := by
    unfold g cosineClockProfile A
    rw [mul_add,clockCharacter_add]
    congr 1
    unfold clockCharacter
    push_cast
    ring_nf
  have hVol : volume.real clockInterval=1 := by
    rw [measureReal_def,clockInterval_volume,ENNReal.toReal_one]
  have hFin : volume clockInterval < ∞ := by rw [clockInterval_volume]; exact ENNReal.one_lt_top
  have hBound (j : ℕ) : ‖(∫ x in clockInterval, f j x)-(∫ x in clockInterval, g j x)‖ ≤
      2*Real.pi*|freq| * E j := by
    rw [← integral_sub (hF j) (hG j)]
    have hh := norm_setIntegral_le_of_norm_le_const hFin
      (f := fun x => f j x-g j x) (C := 2*Real.pi*|freq| * E j) (fun x _ => by
        change ‖f j x - g j x‖ ≤ _
        rw [hGform]
        unfold f
        refine (clockCharacter_lipschitz _ _).trans ?_
        rw [← mul_sub,abs_mul,mul_assoc,mul_assoc]
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hProfile j x) (abs_nonneg freq))
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le)))
    simpa only [hVol,one_mul,mul_one] using hh
  change Tendsto (fun j => ‖∫ x in clockInterval, f j x‖) atTop (𝓝 ‖M‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero_norm' _ (by simpa using hE.const_mul (2*Real.pi*|freq|))
  filter_upwards with j
  rw [norm_norm, Real.norm_eq_abs, ← hmean j]
  exact (abs_norm_sub_norm_le _ _).trans (hBound j)

/-- At every nonzero frequency the return means are eventually separated
from modulus one. This is the spectral obstruction required for a
normalized eigenfunction, prior to the measurable flow reduction. -/
theorem returnMean_eventually_strict (d : ClockDenominators) {c freq : ℝ}
    (hc : c≠0) (hfreq : freq≠0) :
    ∃ b<1, ∀ᶠ j in atTop, ‖d.returnMean c freq j‖<b := by
  let v := ‖∫ x in clockInterval, cosineClockProfile (2*Real.pi*freq*c) x‖
  have hA : 2*Real.pi*freq*c≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hfreq) hc
  have hv : v<1 := cosineClockProfile_strict_average hA
  let b := (v+1)/2
  have h₁ : v<b := by dsimp [b]; linarith
  have h₂ : b<1 := by dsimp [b]; linarith
  exact ⟨b,h₂,(d.returnMean_norm_tendsto c freq).eventually (gt_mem_nhds h₁)⟩

end ClockDenominators

#print axioms ClockDenominators.returnMean_norm_tendsto
#print axioms ClockDenominators.returnMean_eventually_strict

end
end AutonomousStrange
