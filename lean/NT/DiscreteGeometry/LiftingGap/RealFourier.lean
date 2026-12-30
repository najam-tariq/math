import Mathlib

namespace CohnElkies
open MeasureTheory Set Filter FourierTransform
open scoped FourierTransform Topology
noncomputable section

def cosine (r x : ℝ) : ℝ := Real.cos (2*Real.pi*r*x)
def sine (r x : ℝ) : ℝ := Real.sin (2*Real.pi*r*x)

def realTransform (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x, f x * cosine r x

def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := (f x : ℂ)

theorem integrable_complexify_iff (f : ℝ → ℝ) : Integrable (complexify f) ↔ Integrable f := by
  constructor
  · intro h
    simpa [complexify, Function.comp_def] using Complex.reCLM.integrable_comp h
  · intro h
    exact Complex.ofRealCLM.integrable_comp h

theorem integrable_mul_cosine {f : ℝ → ℝ} (hf : Integrable f) (r : ℝ) :
    Integrable (fun x => f x*cosine r x) := by
  refine hf.mul_bdd (g := cosine r) (c := 1) (by unfold cosine; fun_prop) ?_
  exact Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs,cosine] using Real.abs_cos_le_one _)

theorem cosine_symm (r x : ℝ) : cosine r x=cosine x r := by
  unfold cosine
  congr 1
  ring

theorem cosine_neg (r x : ℝ) : cosine (-r) x=cosine r x := by
  unfold cosine
  rw [show 2*Real.pi*(-r)*x = -(2*Real.pi*r*x) by ring,Real.cos_neg]

theorem cosine_neg_right (r x : ℝ) : cosine r (-x)=cosine r x := by
  rw [cosine_symm r (-x),cosine_neg,cosine_symm x r]

theorem transform_even (f : ℝ → ℝ) : Function.Even (realTransform f) := by
  intro x
  unfold realTransform
  simp_rw [cosine_neg]

theorem complexFourier_even {f : ℝ → ℝ} (hf : Integrable f) (he : Function.Even f) (r : ℝ) :
    𝓕 (complexify f) r = (realTransform f r : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let K (x : ℝ) : ℂ := Complex.exp ((↑(-2 * Real.pi * x * r) : ℂ)*Complex.I) * complexify f x
  change (∫ x, K x) = _
  have hK : Integrable K := by
    have hi := (integrable_complexify_iff f).2 hf
    refine hi.bdd_mul (f := fun x : ℝ => Complex.exp ((↑(-2*Real.pi*x*r) : ℂ)*Complex.I))
      (by fun_prop) (c := 1) ?_
    exact Eventually.of_forall (fun x => by simp [Complex.norm_exp])
  have hKR (x : ℝ) : (K x).re = f x*cosine r x := by
    simp only [K,Complex.mul_re,complexify, Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re,cosine]
    rw [show -2*Real.pi*x*r = -(2*Real.pi*r*x) by ring,Real.cos_neg]
    ring
  have hKI (x : ℝ) : (K x).im = -(f x*sine r x) := by
    simp only [K,Complex.mul_im,complexify, Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
      Complex.exp_ofReal_mul_I_im,sine]
    rw [show -2*Real.pi*x*r = -(2*Real.pi*r*x) by ring,Real.sin_neg]
    ring
  apply Complex.ext
  · have hR : (∫ x, (K x).re) = (∫ x, K x).re := integral_re hK
    rw [←hR]
    simp_rw [hKR]
    rfl
  · have hI : (∫ x, (K x).im) = (∫ x, K x).im := integral_im hK
    rw [←hI,Complex.ofReal_im]
    have hodd (x : ℝ) : (K (-x)).im = -(K x).im := by
      rw [hKI,hKI,he]
      unfold sine
      rw [mul_neg,Real.sin_neg]
      ring
    have hv := integral_neg_eq_self (fun x => (K x).im) volume
    simp_rw [hodd] at hv
    rw [integral_neg] at hv
    linarith

theorem realTransform_inv {f : ℝ → ℝ} (hf : Integrable f) (hF : Integrable (realTransform f))
    (hc : Continuous f) (he : Function.Even f) (x : ℝ) :
    realTransform (realTransform f) x = f x := by
  have hA := (integrable_complexify_iff f).2 hf
  have hB : 𝓕 (complexify f) = complexify (realTransform f) := funext (complexFourier_even hf he)
  have hC : Continuous (complexify f) := Complex.continuous_ofReal.comp hc
  have hInt : Integrable (𝓕 (complexify f)) := by
    rw [hB]
    exact (integrable_complexify_iff _).2 hF
  have hE := congrFun (hC.fourierInv_fourier_eq hA hInt) x
  rw [hB,Real.fourierInv_eq_fourier_neg,complexFourier_even hF (transform_even f),
    transform_even] at hE
  exact Complex.ofReal_injective hE

end
end CohnElkies
