import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Finset
open scoped BigOperators Classical
namespace FastScramblers
noncomputable section

/-- A physical spectator has d=2m basis states, with m eigenstates for
each sign of its diagonal observable. -/
abbrev BathSite (m : ℕ) := Bool × Fin m

def bathSign {m : ℕ} (z : BathSite m) : ℝ := if z.1 then 1 else -1

def bathField {J : Type*} [Fintype J] {m : ℕ} (σ : J→BathSite m) : ℝ :=
  ∑ j,bathSign (σ j)

lemma bathSite_card (m : ℕ) : Fintype.card (BathSite m)=2*m := by
  simp

def bathExponentialAverage (J : Type*) [Fintype J] (m : ℕ) (z : ℂ) : ℂ :=
  ∑ σ : J→BathSite m, Complex.exp (z*(bathField σ:ℂ))/((2*m:ℕ):ℂ)^(Fintype.card J)

lemma local_bath_exponentialAverage (m : ℕ) [NeZero m] (z : ℂ) :
    (∑ b : BathSite m,Complex.exp (z*(bathSign b:ℂ))/((2*m:ℕ):ℂ))=Complex.cosh z := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have hn : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [bathSign,Bool.false_eq_true,if_false,if_true,Complex.ofReal_neg,Complex.ofReal_one,
    mul_neg,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,Complex.cosh]
  field_simp [hn]

/-- Exact expectation of the full exponential under a normalized
trace on arbitrary hidden physical spectator sites. -/
theorem bath_exponential_factor {J : Type*} [Fintype J] (m : ℕ) [NeZero m] (z : ℂ) :
    bathExponentialAverage J m z=(Complex.cosh z)^Fintype.card J := by
  unfold bathExponentialAverage
  have he (σ : J→BathSite m) :
      Complex.exp (z*(bathField σ:ℂ))/((2*m:ℕ):ℂ)^Fintype.card J =
        ∏ j, Complex.exp (z*(bathSign (σ j):ℂ))/((2*m:ℕ):ℂ) := by
    unfold bathField
    rw [Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum,Finset.prod_div_distrib,
      Finset.prod_const,Finset.card_univ]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : J => fun b : BathSite m => Complex.exp (z*(bathSign b:ℂ))/((2*m:ℕ):ℂ))]
  simp_rw [local_bath_exponentialAverage]
  simp

def bathPhaseAverage (J : Type*) [Fintype J] (m : ℕ) (θ : ℝ) : ℂ :=
  bathExponentialAverage J m ((θ:ℂ)*Complex.I)

/-- Tracing the hidden sites gives exactly one cosine per spectator. -/
theorem bath_phase_factor {J : Type*} [Fintype J] (m : ℕ) [NeZero m] (θ : ℝ) :
    bathPhaseAverage J m θ=(Real.cos θ:ℂ)^Fintype.card J := by
  unfold bathPhaseAverage
  rw [bath_exponential_factor]
  congr 1
  rw [Complex.cosh_mul_I,Complex.ofReal_cos]

lemma abs_cos_le_exp_quad {x : ℝ} (hx : |x|≤1) : |Real.cos x|≤Real.exp (-x^2/8) := by
  have hp : 0<Real.pi := Real.pi_pos
  have hπ : Real.pi<4 := Real.pi_lt_four
  have hπ₂ : 2<Real.pi := by linarith [Real.pi_gt_three]
  have hcos : 0≤Real.cos x := Real.cos_nonneg_of_mem_Icc (by
    have hn := (abs_le.mp hx).1
    have hu := (abs_le.mp hx).2
    constructor <;> linarith)
  have hcos' := Real.cos_le_one_sub_mul_cos_sq (show |x|≤Real.pi by linarith)
  have hquad : (1/8:ℝ)≤2/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hπ.le) (show 0≤4+Real.pi by positivity)]
  rw [abs_of_nonneg hcos]
  apply hcos'.trans
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right hquad (sq_nonneg x)) 1).trans ?_
  rw [show 1-(1/8:ℝ)*x^2=(-x^2/8)+1 by ring]
  exact Real.add_one_le_exp _

/-- Sustained Gaussian dephasing of the off-diagonal scalar factor,
uniformly over a time interval where the phase step has magnitude ≤1. -/
theorem bath_phase_norm_le {J : Type*} [Fintype J] (m : ℕ) [NeZero m] {θ : ℝ} (hθ : |θ|≤1) :
    ‖bathPhaseAverage J m θ‖≤Real.exp (-(Fintype.card J:ℝ)*θ^2/8) := by
  rw [bath_phase_factor,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (Real.exp (-θ^2/8))^Fintype.card J := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_exp_quad hθ) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

#print axioms bath_exponential_factor
#print axioms bath_phase_factor
#print axioms bath_phase_norm_le

end
end FastScramblers
