import NT.DynamicalSystems.AutonomousAttractor.ClockSpectralMean
import NT.DynamicalSystems.AutonomousAttractor.ClockTranslation

namespace AutonomousStrange

open MeasureTheory Set Filter Function
open scoped BigOperators Topology ENNReal
noncomputable section

theorem cosineRoof_periodic (q : ℕ→ℕ) (c : ℝ) : Periodic (cosineRoof q c) 1 := by
  intro x
  unfold cosineRoof
  apply congrArg (fun v : ℝ => 1+c*v)
  apply tsum_congr
  intro i
  apply congrArg (clockWeight q i * ·)
  have h := clockCharacter_sub_int ((q i:ℝ)*(x+1)) (q i:ℤ)
  rw [show (q i:ℝ)*(x+1)-(q i:ℤ)=(q i:ℝ)*x by push_cast; ring] at h
  simpa only [clockCharacter_re] using congrArg Complex.re h.symm

def circleRoof (q : ℕ→ℕ) (c : ℝ) : UnitAddCircle→ℝ :=
  (cosineRoof_periodic q c).lift

@[simp] theorem circleRoof_coe (q : ℕ→ℕ) (c x : ℝ) :
    circleRoof q c (x : UnitAddCircle) = cosineRoof q c x := rfl

theorem continuous_circleRoof {q : ℕ→ℕ} (hq : StrictMono q) (c : ℝ) :
    Continuous (circleRoof q c) :=
  continuous_quot_lift _ (continuous_cosineRoof hq c)

def circleRoofSum (q : ℕ→ℕ) (β c : ℝ) (n : ℕ) (x : UnitAddCircle) : ℝ :=
  ∑ i ∈ Finset.range n, circleRoof q c (x+((i:ℝ)*β : UnitAddCircle))

theorem circleRoofSum_coe (q : ℕ→ℕ) (β c : ℝ) (n : ℕ) (x : ℝ) :
    circleRoofSum q β c n (x : UnitAddCircle) = roofSum q β c n x := by
  unfold circleRoofSum roofSum
  apply Finset.sum_congr rfl
  intro i _
  rw [← AddCircle.coe_add]
  rfl

theorem continuous_circleRoofSum {q : ℕ→ℕ} (hq : StrictMono q) (β c : ℝ) (n : ℕ) :
    Continuous (circleRoofSum q β c n) := by
  unfold circleRoofSum
  apply continuous_finset_sum _
  intro i _
  exact (continuous_circleRoof hq _).comp (continuous_id.add continuous_const)

theorem circle_cocycle_iterate (q : ℕ→ℕ) (β c freq phase : ℝ) (w : UnitAddCircle→ℂ)
    (h : ∀ᵐ x ∂volume, w (x+(β:UnitAddCircle)) =
      clockCharacter (freq*circleRoof q c x-phase)*w x) (n : ℕ) :
    ∀ᵐ x ∂volume, w (x+((n:ℝ)*β:UnitAddCircle)) =
      clockCharacter (freq*circleRoofSum q β c n x-(n:ℝ)*phase)*w x := by
  induction n with
  | zero => simp [circleRoofSum,clockCharacter]
  | succ n ih =>
    have hshift := (measurePreserving_add_right (volume : Measure UnitAddCircle)
      ((n:ℝ)*β:UnitAddCircle)).quasiMeasurePreserving.ae h
    filter_upwards [ih,hshift] with x hx hy
    have he : x+((↑(n+1):ℝ)*β:UnitAddCircle) =
        (x+((n:ℝ)*β:UnitAddCircle))+(β:UnitAddCircle) := by
      rw [add_assoc,← AddCircle.coe_add]
      congr 2
      push_cast
      ring
    rw [he,hy,hx,← mul_assoc,← clockCharacter_add]
    congr 2
    unfold circleRoofSum
    rw [Finset.sum_range_succ]
    push_cast
    ring

theorem ClockDenominators.circle_returns_tendsto_zero (d : ClockDenominators) :
    Tendsto (fun j => ((d.returns j:ℝ)*d.beta : UnitAddCircle)) atTop (𝓝 0) := by
  let δ (j : ℕ) := (d.returns j:ℝ)*d.beta-d.wind j
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ d.return_winding_error
    filter_upwards with j
    have hq : (1:ℝ) ≤ d.q j := by exact_mod_cast d.pos j
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hq
  have ht := (AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp hδ
  have ht' : Tendsto (fun j => (δ j:UnitAddCircle)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ht
  apply ht'.congr
  intro j
  have hw : (↑(d.wind j:ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨d.wind j,by simp⟩
  unfold δ
  rw [AddCircle.coe_sub,hw,sub_zero]

theorem ClockDenominators.returnMean_circle (d : ClockDenominators) (c freq : ℝ) (j : ℕ) :
    d.returnMean c freq j =
      ∫ x : UnitAddCircle, clockCharacter (freq*circleRoofSum d.q d.beta c (d.returns j) x) := by
  rw [← UnitAddCircle.integral_preimage 0]
  unfold returnMean clockInterval
  rw [integral_Icc_eq_integral_Ioc]
  simp only [zero_add,circleRoofSum_coe]

/-- No nonzero frequency admits a measurable unit section coefficient
satisfying the scalar roof cocycle. The constant Fourier phase can be
arbitrary. This is a spectral conclusion about the section equation,
not a construction of the suspended flow. -/
theorem ClockDenominators.no_circle_cocycle_nonzero (d : ClockDenominators)
    {c freq : ℝ} (hc : c≠0) (hfreq : freq≠0) (phase : ℝ) (w : UnitAddCircle→ℂ)
    (hw : Integrable w) (hunit : ∀ᵐ x ∂volume, ‖w x‖=1)
    (hcoc : ∀ᵐ x ∂volume, w (x+(d.beta:UnitAddCircle)) =
      clockCharacter (freq*circleRoof d.q c x-phase)*w x) : False := by
  let P (j : ℕ) (x : UnitAddCircle) :=
    clockCharacter (freq*circleRoofSum d.q d.beta c (d.returns j) x-(d.returns j:ℝ)*phase)
  have hI (j : ℕ) : Integrable (P j) := by
    have hchar : Continuous clockCharacter := by unfold clockCharacter; fun_prop
    have hP : Continuous (P j) := hchar.comp
      ((continuous_const.mul (continuous_circleRoofSum d.strict d.beta c (d.returns j))).sub continuous_const)
    exact hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNorm (j : ℕ) : ‖∫ x, P j x‖=‖d.returnMean c freq j‖ := by
    have he (x : UnitAddCircle) : P j x =
        clockCharacter (-(d.returns j:ℝ)*phase) *
          clockCharacter (freq*circleRoofSum d.q d.beta c (d.returns j) x) := by
      unfold P
      rw [← clockCharacter_add]
      congr 1
      ring
    have hInt : (∫ x, P j x) = clockCharacter (-(d.returns j:ℝ)*phase) *
        (∫ x : UnitAddCircle, clockCharacter (freq*circleRoofSum d.q d.beta c (d.returns j) x)) := by
      calc
        _ = ∫ x : UnitAddCircle, clockCharacter (-(d.returns j:ℝ)*phase) *
            clockCharacter (freq*circleRoofSum d.q d.beta c (d.returns j) x) :=
          integral_congr_ae (Eventually.of_forall he)
        _ = _ := integral_const_mul _ _
    rw [hInt,norm_mul,clockCharacter_norm,one_mul,← d.returnMean_circle c freq j]
  have hBound (j : ℕ) :
      ‖(∫ x, P j x)-1‖ ≤ ∫ x : UnitAddCircle, ‖w (x+((d.returns j:ℝ)*d.beta:UnitAddCircle))-w x‖ := by
    have hI1 : Integrable (fun _ : UnitAddCircle => (1:ℂ)) := integrable_const _
    have hConst : (∫ _ : UnitAddCircle, (1:ℂ))=1 := by simp [measureReal_def,AddCircle.measure_univ]
    rw [← hConst,← integral_sub (hI j) hI1]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [hunit,circle_cocycle_iterate d.q d.beta c freq phase w hcoc (d.returns j)] with x hux he
    change ‖P j x-1‖ = ‖w (x+((d.returns j:ℝ)*d.beta:UnitAddCircle))-w x‖
    change w (x+((d.returns j:ℝ)*d.beta:UnitAddCircle)) = P j x*w x at he
    rw [he,← sub_one_mul,norm_mul,hux,mul_one]
  obtain ⟨b,hb,hEventually⟩ := d.returnMean_eventually_strict hc hfreq
  have hSmall := (circle_translation_L1 hw).comp d.circle_returns_tendsto_zero
  have hEv := (Metric.tendsto_nhds.mp hSmall) ((1-b)/2) (by linarith)
  suffices hFalse : ∀ᶠ j : ℕ in atTop, False by
    obtain ⟨_,hf⟩ := hFalse.exists
    exact hf
  filter_upwards [hEventually,hEv] with j hj hsmall
  change dist (∫ x : UnitAddCircle, ‖w (x+((d.returns j:ℝ)*d.beta:UnitAddCircle))-w x‖) 0 < _ at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hsmall
  have hReverse := norm_sub_norm_le (1:ℂ) (∫ x, P j x)
  rw [norm_one,norm_sub_rev,hNorm] at hReverse
  linarith only [hj,hsmall,hReverse,hBound j,hb]

theorem circle_rotation_ergodic_of_irrational {β : ℝ} (hβ : Irrational β) :
    Ergodic (fun x : UnitAddCircle => x + (β:UnitAddCircle)) := by
  apply AddCircle.ergodic_add_right.mpr
  by_contra hn
  let n := addOrderOf (β:UnitAddCircle)
  have hn0 : n≠0 := hn
  have hz : ((n:ℝ)*β:UnitAddCircle)=0 := by
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  rw [AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨m,hm⟩ := hz
  have he : (m:ℝ) = (n:ℝ)*β := by simpa only [zsmul_one] using hm
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn0
  have hRat : β=(m:ℝ)/(n:ℝ) := (eq_div_iff hn').mpr (by rw [mul_comm]; exact he.symm)
  exact (irrational_iff_ne_rational β).mp hβ m (n:ℤ)
    (by exact_mod_cast hn0) (by exact_mod_cast hRat)

/-- In the irrational-rotation case the unit-modulus normalization is
a consequence of ergodicity, so any integrable solution at a nonzero
frequency is zero almost everywhere. -/
theorem ClockDenominators.circle_cocycle_ae_zero_of_irrational (d : ClockDenominators)
    (hβ : Irrational d.beta) {c freq : ℝ} (hc : c≠0) (hfreq : freq≠0) (phase : ℝ)
    (w : UnitAddCircle→ℂ) (hw : Integrable w)
    (hcoc : ∀ᵐ x ∂volume, w (x+(d.beta:UnitAddCircle)) =
      clockCharacter (freq*circleRoof d.q c x-phase)*w x) :
    w =ᵐ[volume] fun _ => 0 := by
  by_contra hn
  have hNormInv : (fun x : UnitAddCircle => ‖w x‖) ∘ (fun x => x+(d.beta:UnitAddCircle))
      =ᵐ[volume] fun x => ‖w x‖ := by
    filter_upwards [hcoc] with x he
    change ‖w (x+(d.beta:UnitAddCircle))‖=‖w x‖
    rw [he,norm_mul,clockCharacter_norm,one_mul]
  obtain ⟨a,ha⟩ := (circle_rotation_ergodic_of_irrational hβ).ae_eq_const_of_ae_eq_comp_ae
    hw.norm.aestronglyMeasurable hNormInv
  have hne : a≠0 := by
    intro h0
    apply hn
    filter_upwards [ha] with x hx
    exact norm_eq_zero.mp (hx.trans h0)
  obtain ⟨x,hx⟩ := ha.exists
  have hp : 0<a := lt_of_le_of_ne ((norm_nonneg (w x)).trans_eq hx) (Ne.symm hne)
  let z : UnitAddCircle→ℂ := fun x => (a:ℂ)⁻¹*w x
  have hz : Integrable z := hw.const_mul _
  have hunit : ∀ᵐ x ∂volume, ‖z x‖=1 := by
    filter_upwards [ha] with x hx
    change ‖w x‖=a at hx
    simp only [z,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hx]
    exact inv_mul_cancel₀ hne
  have he : ∀ᵐ x ∂volume, z (x+(d.beta:UnitAddCircle)) =
      clockCharacter (freq*circleRoof d.q c x-phase)*z x := by
    filter_upwards [hcoc] with x hx
    dsimp [z]
    rw [hx]
    ring
  exact d.no_circle_cocycle_nonzero hc hfreq phase z hz hunit he

#print axioms ClockDenominators.circle_returns_tendsto_zero
#print axioms ClockDenominators.no_circle_cocycle_nonzero
#print axioms ClockDenominators.circle_cocycle_ae_zero_of_irrational

end
end AutonomousStrange
