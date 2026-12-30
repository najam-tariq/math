import Mathlib.Analysis.Calculus.Taylor

namespace FeigenbaumTangency

open Set

/-- A two-endpoint affine enclosure plus a second derivative bound
controls the actual derivative. The step size is explicit so the
analytic estimate can be used with a finite rational jet oracle. -/
theorem derivative_error_of_affine_values {f : ℝ→ℝ} {x h c v E M : ℝ}
    (hh : 0<h) (hf : ContDiff ℝ 2 f)
    (hM : ∀ y∈Icc x (x+h), |iteratedDeriv 2 f y|≤M)
    (h₀ : |f x-c|≤E) (h₁ : |f (x+h)-(c+h*v)|≤E) :
    |deriv f x-v|≤(2*E+M*h^2)/h := by
  let I := Icc x (x+h)
  have hxs : x<x+h := by linarith
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hxs
  have hleft : x∈I := left_mem_Icc.mpr hxs.le
  have hright : x+h∈I := right_mem_Icc.mpr hxs.le
  have hd (k : ℕ) (hk : k≤2) (y : ℝ) (hy : y∈I) :
      iteratedDerivWithin k f I y=iteratedDeriv k f y :=
    iteratedDerivWithin_eq_iteratedDeriv hI (hf.of_le (by exact_mod_cast hk)).contDiffAt hy
  have hBound (y : ℝ) (hy : y∈I) : ‖iteratedDerivWithin (1+1) f I y‖≤M := by
    rw [hd _ (by decide) _ hy,Real.norm_eq_abs]
    exact hM y hy
  have hT := taylor_mean_remainder_bound (n:=1) hxs.le hf.contDiffOn hright hBound
  have hPoly : taylorWithinEval f 1 I x (x+h)=f x+h*deriv f x := by
    rw [show (1:ℕ)=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval,hd (0+1) (by decide) _ hleft]
    simp [iteratedDeriv_one,smul_eq_mul]
  rw [hPoly,Real.norm_eq_abs] at hT
  have hTar : |f (x+h)-(f x+h*deriv f x)|≤M*h^2 := by simpa using hT
  have hF : |f (x+h)-f x-h*v|≤2*E := by
    have he : f (x+h)-f x-h*v = (f (x+h)-(c+h*v))-(f x-c) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  have he : h*(deriv f x-v) = (f (x+h)-f x-h*v)-(f (x+h)-(f x+h*deriv f x)) := by ring
  have hB : |h*(deriv f x-v)|≤2*E+M*h^2 := by
    rw [he]
    exact (abs_sub _ _).trans (add_le_add hF hTar)
  rw [abs_mul,abs_of_pos hh,mul_comm] at hB
  exact (le_div_iff₀ hh).2 hB

#print axioms derivative_error_of_affine_values
end FeigenbaumTangency
