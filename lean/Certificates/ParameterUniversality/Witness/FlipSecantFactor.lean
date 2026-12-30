import Witness.AppendixASuperstableCenter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

namespace FeigenbaumTangency

open Set Filter Function MeasureTheory
open scoped Topology Interval
noncomputable section

/-- The derivative averaged across a secant, including its diagonal. -/
def secantMean (f : ℝ→ℝ) (a b : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, deriv f (a+t*(b-a))

theorem secantMean_mul {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    (b-a)*secantMean f a b=f b-f a := by
  by_cases hh : b=a
  · subst b
    ring
  have hz : b-a≠0 := sub_ne_zero.mpr hh
  unfold secantMean
  simp only [add_comm a]
  rw [intervalIntegral.integral_comp_mul_right (f:=fun y => deriv f (y+a)) hz,zero_mul,one_mul,
    intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel,
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc hf.contDiffOn]
  rw [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hz,one_mul]

@[simp] theorem secantMean_diagonal (f : ℝ→ℝ) (x : ℝ) :
    secantMean f x x=deriv f x := by simp [secantMean]

/-- A smooth secant factor extends the second-return quotient across
the continued fixed point. It equals one plus the old multiplier there. -/
def flipSecantFactor (f : ℝ→ℝ) (x : ℝ) : ℝ := 1+secantMean f x (f x)

theorem flipSecantFactor_at_fixed {f : ℝ→ℝ} {x : ℝ} (h : f x=x) :
    flipSecantFactor f x=1+deriv f x := by unfold flipSecantFactor; rw [h,secantMean_diagonal]

theorem flipSecantFactor_identity {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    f (f x)-x=(f x-x)*flipSecantFactor f x := by
  unfold flipSecantFactor
  rw [mul_add,mul_one,secantMean_mul hf]
  ring

/-- An off-diagonal factor zero has least period two. Its actual
multiplier is determined by the product derivative, without dividing
by a small displacement. -/
theorem flipSecantFactor_period_two {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) {x d : ℝ}
    (hmove : f x≠x) (hz : flipSecantFactor f x=0)
    (hd : HasDerivAt (flipSecantFactor f) d x) :
    minimalPeriod f x=2 ∧ HasDerivAt (f^[2]) (1+(f x-x)*d) x := by
  have hPer : IsPeriodicPt f 2 x := by
    change (f^[2]) x=x
    rw [iterate_succ_apply',iterate_one]
    apply sub_eq_zero.mp
    rw [flipSecantFactor_identity hf,hz,mul_zero]
  have ht := hPer.minimalPeriod_le (by decide : 0<2)
  have htp := hPer.minimalPeriod_pos (by decide : 0<2)
  have h₁ : minimalPeriod f x≠1 := by
    intro h1
    have he := isPeriodicPt_minimalPeriod f x
    rw [h1] at he
    apply hmove
    change (f^[1]) x=x at he
    simpa only [iterate_one] using he
  refine ⟨by omega,?_⟩
  have hfD := (hf.differentiable one_ne_zero x).hasDerivAt
  have hi := hasDerivAt_id x
  have H := hi.add ((hfD.sub hi).mul hd)
  simp only [hz,mul_zero,zero_add] at H
  apply H.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  rw [iterate_succ_apply',iterate_one]
  change f (f y) = y+(f y-y)*flipSecantFactor f y
  linarith only [flipSecantFactor_identity hf y]

theorem flipSecantFactor_attracting_pair {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) {x d : ℝ}
    (hmove : f x≠x) (hz : flipSecantFactor f x=0)
    (hd : HasDerivAt (flipSecantFactor f) d x)
    (hlo : -2 < (f x-x)*d) (hhi : (f x-x)*d < 0) :
    minimalPeriod f x=2 ∧ |deriv (f^[2]) x|<1 := by
  obtain ⟨hp,hm⟩ := flipSecantFactor_period_two hf hmove hz hd
  refine ⟨hp,?_⟩
  rw [hm.deriv,abs_lt]
  constructor <;> linarith

/-- An exact two-cycle for a dyadic return lifts to an exact doubled
period for the original map. The derivative in the certificate is
also that of this same physical iterate. -/
theorem dyadic_pair_lifts_to_actual_period {f : ℝ→ℝ} {x : ℝ} (n : ℕ)
    (h : minimalPeriod (f^[2^n]) x=2) :
    minimalPeriod f x=2^(n+1) ∧ f^[2^(n+1)]=(f^[2^n])^[2] := by
  have he : f^[2^(n+1)]=(f^[2^n])^[2] := by rw [pow_succ,iterate_mul]
  have hp : IsPeriodicPt f (2^(n+1)) x := by
    change (f^[2^(n+1)]) x=x
    have hh := isPeriodicPt_minimalPeriod (f^[2^n]) x
    rw [h] at hh
    rw [he]
    exact hh
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp.minimalPeriod_dvd
  have hn : ¬j≤n := by
    intro hle
    have hd : minimalPeriod f x ∣ 2^n := hj'.symm ▸ pow_dvd_pow 2 hle
    have h0 : IsPeriodicPt (f^[2^n]) 1 x := by
      change ((f^[2^n])^[1]) x=x
      rw [iterate_one]
      exact isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
    have hl := h0.minimalPeriod_le (by decide : 0<1)
    omega
  exact ⟨hj'.trans (congrArg (fun z : ℕ => (2:ℕ)^z) (by omega)),he⟩

#print axioms secantMean_mul
#print axioms flipSecantFactor_period_two
#print axioms flipSecantFactor_attracting_pair
#print axioms dyadic_pair_lifts_to_actual_period
end
end FeigenbaumTangency
