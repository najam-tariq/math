import NT.DynamicalSystems.AutonomousAttractor.ClockRoofExpansion

namespace AutonomousStrange

open Filter
open scoped Topology

noncomputable section

/-- Jordan's inequality converts a nearest-integer winding error into the
lower bound on the denominator of a geometric sum. -/
theorem clockCharacter_winding_lower (x : ℝ) (m : ℤ) (h : |x-m|≤1/2) :
    4*|x-m| ≤ ‖clockCharacter x-1‖ := by
  rw [← clockCharacter_sub_int x m,clockCharacter,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [show 2*Real.pi*(x-m)/2=Real.pi*(x-m) by ring]
  have ha : |Real.pi*(x-m)| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hj := Real.mul_abs_le_abs_sin ha
  rw [abs_mul,abs_of_pos Real.pi_pos, show 2/Real.pi*(Real.pi*|x-m|)=2*|x-m| by
    field_simp] at hj
  linarith only [hj]

/-- The denominator and numerator conditions used in the paper's
continued-fraction argument, with index zero denoting the first selected
denominator. These are inputs, not a construction of the Cantor family. -/
structure ClockDenominators where
  beta : ℝ
  q : ℕ → ℕ
  p : ℕ → ℤ
  strict : StrictMono q
  pos : ∀ j, 0 < q j
  growth : ∀ j, Real.exp ((q j:ℝ)^2) ≤ (q (j+1):ℝ)
  lower : ∀ j, ((q j:ℝ)+(q (j+1):ℝ))⁻¹ ≤ |(q j:ℝ)*beta-p j|
  upper : ∀ j, |(q j:ℝ)*beta-p j| ≤ ((q (j+1):ℝ))⁻¹

namespace ClockDenominators

def blockCount (d : ClockDenominators) (j : ℕ) : ℕ :=
  ⌊Real.exp (d.q j:ℝ)/(d.q j:ℝ)⌋₊

def returns (d : ClockDenominators) (j : ℕ) : ℕ :=
  d.q j*d.blockCount j

def wind (d : ClockDenominators) (j : ℕ) : ℤ :=
  (d.blockCount j:ℤ)*d.p j

theorem q_atTop (d : ClockDenominators) :
    Tendsto (fun j => (d.q j:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp d.strict.tendsto_atTop

theorem return_duration_bounds (d : ClockDenominators) (j : ℕ) :
    Real.exp (d.q j:ℝ)-(d.q j:ℝ) ≤ (d.returns j:ℝ) ∧
      (d.returns j:ℝ) ≤ Real.exp (d.q j:ℝ) := by
  let q : ℝ := d.q j
  have hq : 0<q := by
    change 0 < (d.q j:ℝ)
    exact_mod_cast d.pos j
  have hf := Nat.floor_le (show 0≤Real.exp q/q by positivity)
  have hA := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (Real.exp q/q))
  have hB := (le_div_iff₀ hq).mp hf
  change (_ : ℝ)-(d.q j:ℝ) ≤ _ ∧ _ ≤ _
  unfold returns blockCount
  rw [Nat.cast_mul]
  change Real.exp q-q ≤ q*↑⌊Real.exp q/q⌋₊ ∧ q*↑⌊Real.exp q/q⌋₊ ≤ Real.exp q
  constructor <;> nlinarith only [hA,hB]

theorem return_amplitude (d : ClockDenominators) :
    Tendsto (fun j => (d.returns j:ℝ)*clockWeight d.q j) atTop (𝓝 1) := by
  have hf := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp d.q_atTop
  have hzero : Tendsto (fun j => (d.q j:ℝ)*clockWeight d.q j) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,pow_one,clockWeight] using hf
  have hed : Tendsto (fun j => (d.returns j:ℝ)*clockWeight d.q j-1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hzero
    filter_upwards with j
    obtain ⟨hl,hu⟩ := d.return_duration_bounds j
    have hw := (weight_pos d.q j).le
    have hm : Real.exp (d.q j:ℝ)*clockWeight d.q j=1 := by
      rw [clockWeight,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hhi := mul_le_mul_of_nonneg_right hu hw
    rw [hm] at hhi
    have hlo := mul_le_mul_of_nonneg_right hl hw
    rw [sub_mul,hm] at hlo
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hhi)]
    linarith only [hlo]
  simpa only [sub_add_cancel,zero_add] using hed.add_const 1

theorem q_sq_sub_q_atTop (d : ClockDenominators) :
    Tendsto (fun j => (d.q j:ℝ)^2-(d.q j:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ d.q_atTop
  filter_upwards [d.q_atTop.eventually_ge_atTop (2:ℝ)] with j hj
  change (d.q j:ℝ) ≤ (d.q j:ℝ)^2-(d.q j:ℝ)
  nlinarith only [mul_nonneg (show 0≤(d.q j:ℝ) by positivity) (sub_nonneg.mpr hj)]

theorem return_resonance (d : ClockDenominators) :
    Tendsto (fun j => (d.returns j:ℝ)*|(d.q j:ℝ)*d.beta-d.p j|) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp d.q_sq_sub_q_atTop
  apply squeeze_zero_norm' _ he
  filter_upwards with j
  let q : ℝ := d.q j
  have hq' : (0:ℝ)<d.q (j+1) := by exact_mod_cast d.pos (j+1)
  have hG := (inv_le_inv₀ hq' (Real.exp_pos (q^2))).mpr (d.growth j)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change (d.returns j:ℝ)*|q*d.beta-d.p j| ≤ Real.exp (-(q^2-q))
  calc
    _ ≤ Real.exp q * ((d.q (j+1):ℝ))⁻¹ :=
      mul_le_mul (d.return_duration_bounds j).2 (d.upper j) (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp q*(Real.exp (q^2))⁻¹ := mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_neg,← Real.exp_add]; congr 1; ring

theorem return_winding_error (d : ClockDenominators) :
    Tendsto (fun j => (d.q j:ℝ)*|(d.returns j:ℝ)*d.beta-d.wind j|) atTop (𝓝 0) := by
  apply d.return_resonance.congr
  intro j
  change (d.returns j:ℝ)*|(d.q j:ℝ)*d.beta-d.p j| =
    (d.q j:ℝ)*|(d.returns j:ℝ)*d.beta-d.wind j|
  unfold returns wind
  push_cast
  rw [show (d.q j:ℝ)*d.blockCount j*d.beta-(d.blockCount j:ℝ)*d.p j =
    (d.blockCount j:ℝ)*((d.q j:ℝ)*d.beta-d.p j) by ring,
    abs_mul,abs_of_nonneg (show (0:ℝ)≤(d.blockCount j:ℝ) by positivity)]
  ring

theorem denominator_gap (d : ClockDenominators) :
    Tendsto (fun j => (d.q (j+1):ℝ)-(d.q j:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ d.q_sq_sub_q_atTop
  filter_upwards with j
  have h := (Real.add_one_le_exp ((d.q j:ℝ)^2)).trans (d.growth j)
  change (d.q j:ℝ)^2-(d.q j:ℝ) ≤ _
  linarith only [h]

theorem earlier_spectral_denominator (d : ClockDenominators) (j i : ℕ) (hi : i < j) :
    ((d.q j:ℝ))⁻¹ ≤ ‖clockCharacter ((d.q i:ℝ)*d.beta)-1‖ := by
  have hk := d.pos i
  have hinc : d.q i < d.q (i+1) := d.strict (Nat.lt_succ_self i)
  have h2 : (2:ℝ) ≤ d.q (i+1) := by exact_mod_cast (show 2≤d.q (i+1) by omega)
  have hq0 : (0:ℝ) < (d.q (i+1):ℝ) := lt_of_lt_of_le (by norm_num) h2
  have hb := (d.upper i).trans ((inv_le_inv₀ hq0 (by norm_num : (0:ℝ)<2)).mpr h2)
  rw [inv_eq_one_div] at hb
  have hnorm := clockCharacter_winding_lower _ (d.p i) hb
  have hSum : (d.q i:ℝ)+(d.q (i+1):ℝ) ≤ 2*(d.q j:ℝ) := by
    have h1 : (d.q i:ℝ) ≤ d.q j := by exact_mod_cast (d.strict hi).le
    have h2 : (d.q (i+1):ℝ) ≤ d.q j :=
      by exact_mod_cast d.strict.monotone (by omega : i+1≤j)
    linarith only [h1,h2]
  have hJ : (0:ℝ)<(d.q j:ℝ) := by exact_mod_cast d.pos j
  have hI : (0:ℝ)<(d.q i:ℝ) := by exact_mod_cast d.pos i
  have hMin := ((inv_le_inv₀ (mul_pos (by norm_num : (0:ℝ)<2) hJ)
    (add_pos hI hq0)).mpr hSum).trans (d.lower i)
  calc
    _ = 2*(2*(d.q j:ℝ))⁻¹ := by field_simp [hJ.ne']
    _ ≤ 2*|(d.q i:ℝ)*d.beta-d.p i| := mul_le_mul_of_nonneg_left hMin (by norm_num)
    _ ≤ _ := by linarith only [hnorm,abs_nonneg ((d.q i:ℝ)*d.beta-d.p i)]

/-- The precise return times (q_jlfloor exp(q_j)/q_j
floor)
from the manuscript satisfy the hypotheses of the analytic proof. -/
def returnData (d : ClockDenominators) : ClockReturnData where
  beta := d.beta
  q := d.q
  N := d.returns
  nearest := d.p
  wind := d.wind
  q_strict := d.strict
  q_pos := d.pos
  older_denominator := d.earlier_spectral_denominator
  amplitude := d.return_amplitude
  return_error := d.return_winding_error
  resonance_error := d.return_resonance
  gap := d.denominator_gap

theorem uniform_cosine_profile (d : ClockDenominators) (c : ℝ) :
    ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ j x,
      |roofSum d.q d.beta c (d.returns j) x-
        ((d.returns j:ℝ)+c*Real.cos (2*Real.pi*((d.q j:ℝ)*x)))| ≤ E j :=
  d.returnData.roof_uniform_return_profile c

end ClockDenominators

#print axioms clockCharacter_winding_lower
#print axioms ClockDenominators.returnData
#print axioms ClockDenominators.uniform_cosine_profile

end
end AutonomousStrange
