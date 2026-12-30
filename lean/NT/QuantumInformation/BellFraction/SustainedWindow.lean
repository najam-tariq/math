import NT.QuantumInformation.BellFraction.BiasedBath
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology
namespace FixedFractionBell
noncomputable section

def windowStart (n : ℕ) : ℝ := Real.sqrt (Real.log (n:ℝ))

/-- g = (log n)⁻¹/⁴ / sqrt n, using real square roots. -/
def coupling (n : ℕ) : ℝ := 1/(Real.sqrt (windowStart n)*Real.sqrt (n:ℝ))

theorem coupling_window_sq {n : ℕ} (hn : 0<n) (hx : 0<Real.log (n:ℝ)) :
    (coupling n*windowStart n)^2=windowStart n/(n:ℝ) := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hT : 0<windowStart n := Real.sqrt_pos.mpr hx
  unfold coupling
  rw [mul_pow,div_pow,one_pow,mul_pow,Real.sq_sqrt hT.le,Real.sq_sqrt hn'.le]
  field_simp [hT.ne',hn'.ne']

theorem window_small_angle :
    ∀ᶠ n : ℕ in atTop,0<n ∧ 0<Real.log (n:ℝ) ∧
      (12*(coupling n*windowStart n))^2≤1 := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1
  have hs := hn.eventually (Real.isLittleO_log_id_atTop.def (by norm_num : 0<(1/144:ℝ)))
  filter_upwards [eventually_gt_atTop (0:ℕ),hlog,hs] with n hn₀ hl hs
  have hl₀ : 0<Real.log (n:ℝ) := zero_lt_one.trans_le hl
  have hc₀ : 0<(n:ℝ) := Nat.cast_pos.mpr hn₀
  refine ⟨hn₀,hl₀,?_⟩
  change ‖Real.log (n:ℝ)‖≤(1/144:ℝ)*‖(n:ℝ)‖ at hs
  rw [Real.norm_of_nonneg hl₀.le,Real.norm_of_nonneg hc₀.le] at hs
  have hT : windowStart n≤Real.log (n:ℝ) := by
    unfold windowStart
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hl₀.le).mp
    rw [Real.sq_sqrt hl₀.le]
    exact le_self_pow₀ hl (by decide)
  rw [mul_pow,coupling_window_sq hn₀ hl₀]
  have he := (div_le_iff₀ hc₀).mpr (hT.trans hs)
  linarith only [he]

/-- Uniform scalar dephasing envelope at the source's parameters:
T ≤ t ≤ 2T, Bell gap between two and six, at least n/2 hidden spins. -/
theorem old_window_dephasing {b : ℝ} (hb : |b|<1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (J : Type*) [Fintype J] [DecidableEq J] (ε : J→Bool) (Δ t : ℝ),
        (n:ℝ)/2≤Fintype.card J → 2≤|Δ| → |Δ|≤6 →
        windowStart n≤t → t≤2*windowStart n →
        ‖hiddenPhase ε b (t*coupling n*Δ)‖ ≤
          Real.exp (-(1-b^2)*windowStart n/4) := by
  filter_upwards [window_small_angle] with n hn J _ _ ε Δ t hJ hΔ₁ hΔ₂ ht₁ ht₂
  obtain ⟨hn₀,hl,hθ⟩ := hn
  let g := coupling n
  let T := windowStart n
  have hT : 0≤T := Real.sqrt_nonneg _
  have hg : 0≤g := by unfold g coupling; positivity
  have ht : 0≤t := hT.trans ht₁
  have ha : |t*g*Δ|=t*g*|Δ| := by rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hg]
  have hupper : t*g*|Δ|≤12*(g*T) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right ht₂ hg) hΔ₂ (abs_nonneg _) (by positivity)
    linarith only [h]
  have hθ' : |t*g*Δ|≤1 := by
    rw [ha]
    apply hupper.trans
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp (by simpa only [one_pow] using hθ)
  refine (hiddenPhase_dephasing ε hb.le hθ').trans (Real.exp_le_exp.mpr ?_)
  have hlow : 2*(g*T)≤|t*g*Δ| := by
    rw [ha]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right ht₁ hg) hΔ₁ (by norm_num) (by positivity)
    linarith only [h]
  have hlow₂ := pow_le_pow_left₀ (by positivity : 0≤2*(g*T)) hlow 2
  rw [sq_abs,mul_pow,coupling_window_sq hn₀ hl] at hlow₂
  have hmass : 2*T≤(Fintype.card J:ℝ)*(t*g*Δ)^2 := by
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn₀
    have hh : 4*T≤(t*g*Δ)^2*n := by
      apply (div_le_iff₀ hn').mp
      simpa only [mul_div_assoc,show (2:ℝ)^2=4 by norm_num] using hlow₂
    have h := mul_le_mul_of_nonneg_right hJ (sq_nonneg (t*g*Δ))
    linarith only [hh,h]
  have hb₀ : 0≤1-b^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg b) zero_le_one).mpr hb.le
    rwa [sq_abs,one_pow,← sub_nonneg] at hh
  nlinarith only [mul_le_mul_of_nonneg_left hmass hb₀]

theorem old_envelope_tends_zero {b : ℝ} (hb : |b|<1) :
    Tendsto (fun n : ℕ => Real.exp (-(1-b^2)*windowStart n/4)) atTop (𝓝 0) := by
  have hb₀ : 0<1-b^2 := by
    have hh := (sq_lt_sq₀ (abs_nonneg b) zero_le_one).mpr hb
    rwa [sq_abs,one_pow,← sub_pos] at hh
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT : Tendsto windowStart atTop atTop := by
    unfold windowStart
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp (Real.tendsto_log_atTop.comp hn)
  have hminus : Tendsto (fun n => -((1-b^2)/4)*windowStart n) atTop atBot :=
    hT.const_mul_atTop_of_neg (neg_lt_zero.mpr (div_pos hb₀ (by norm_num)))
  convert Real.tendsto_exp_atBot.comp hminus using 1
  ext n
  simp only [Function.comp_apply]
  congr 1
  ring

#print axioms old_window_dephasing
#print axioms old_envelope_tends_zero
end
end FixedFractionBell
