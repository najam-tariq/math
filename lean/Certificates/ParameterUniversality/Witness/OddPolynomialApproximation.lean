import Witness.SignedBracketAveraging
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace FeigenbaumTangency

open Set Filter Function Polynomial
open scoped Topology Polynomial
noncomputable section

private theorem shapeSmooth_of_order {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ) :
    ContDiff ℝ n f := hf.of_le (show ((n:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)
      from WithTop.coe_le_coe.mpr le_top)

/-- Any real polynomial has an exact polynomial primitive with a
prescribed value at zero. -/
theorem exists_polynomial_primitive_zero (p : ℝ[X]) :
    ∃ q : ℝ[X], q.derivative=p ∧ q.eval 0=0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨a,ha,ha0⟩ := hp
    obtain ⟨b,hb,hb0⟩ := hr
    exact ⟨a+b,by rw [derivative_add,ha,hb],by rw [eval_add,ha0,hb0,add_zero]⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/((n:ℝ)+1)),?_,?_⟩
    · rw [derivative_monomial_succ]
      rw [div_mul_cancel₀ _ (by positivity)]
    · rw [eval_monomial,zero_pow (by omega : n+1≠0),mul_zero]

theorem exists_polynomial_primitive_with_value (p : ℝ[X]) (y : ℝ) :
    ∃ q : ℝ[X], q.derivative=p ∧ q.eval 0=y := by
  obtain ⟨q,hq,hq0⟩ := exists_polynomial_primitive_zero p
  exact ⟨q+C y,by rw [derivative_add,derivative_C,hq,add_zero],by rw [eval_add,hq0,eval_C,zero_add]⟩

/-- Polynomial approximation in every specified finite derivative
norm on the old interval. Integrate a polynomial approximant to
the first derivative and match the value at zero. -/
theorem smooth_field_polynomial_approximation (n : ℕ) (f : ℝ→ℝ)
    (hf : ContDiff ℝ shapeSmoothOrder f) {e : ℝ} (he : 0 < e) :
    ∃ p : ℝ[X], ∀ j ≤ n, ∀ x ∈ Icc (-1:ℝ) 1,
      |iteratedDeriv j (fun t => p.eval t) x-iteratedDeriv j f x| < e := by
  induction n generalizing f e with
  | zero =>
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuous.continuousOn e he
    refine ⟨p,fun j hj x hx => ?_⟩
    have hj' : j=0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [iteratedDeriv_zero,Real.norm_eq_abs] using hp x hx
  | succ n ih =>
    have hd : ContDiff ℝ shapeSmoothOrder (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    obtain ⟨p,hp⟩ := ih (deriv f) hd (half_pos he)
    obtain ⟨q,hq,hq0⟩ := exists_polynomial_primitive_with_value p (f 0)
    have hD : deriv (fun x => q.eval x)=fun x => p.eval x := by
      funext x
      rw [q.deriv,hq]
    have hDiff : Differentiable ℝ (fun x => q.eval x-f x) :=
      q.differentiable.sub (hf.differentiable (by simp [shapeSmoothOrder]))
    have hBound (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
        ‖deriv (fun x => q.eval x-f x) x‖ ≤ e/2 := by
      change ‖deriv ((fun x => q.eval x)-f) x‖≤e/2
      rw [deriv_sub (q.differentiable x) (hf.differentiable (by simp [shapeSmoothOrder]) x),hD]
      have hh := hp 0 (Nat.zero_le _) x hx
      simpa only [iteratedDeriv_zero,Real.norm_eq_abs] using hh.le
    refine ⟨q,fun j hj x hx => ?_⟩
    cases j with
    | zero =>
      have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
      have hh := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => hDiff y) hBound h0 hx
      have habs : |x| ≤ 1 := abs_le.mpr hx
      have hh' : |q.eval x-f x| ≤ e/2*|x| := by
        simpa only [hq0,sub_self,sub_zero,Real.norm_eq_abs] using hh
      simpa only [iteratedDeriv_zero] using hh'.trans_lt
        (((mul_le_mul_of_nonneg_left habs (half_pos he).le).trans_eq (mul_one _)).trans_lt
          (half_lt_self he))
    | succ j =>
      rw [iteratedDeriv_succ',iteratedDeriv_succ',hD]
      exact (hp j (Nat.le_of_succ_le_succ hj) x hx).trans (half_lt_self he)

/-- Smooth even or odd fields can be replaced by same-parity
polynomials while controlling every derivative through the
prescribed finite order, on the entire symmetric interval. -/
theorem parity_field_polynomial_approximation (n : ℕ) (f : ℝ→ℝ)
    (hf : ContDiff ℝ shapeSmoothOrder f) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hParity : ∀ x, f (-x) = s * f x) {e : ℝ} (he : 0 < e) :
    ∃ p : ℝ[X], (∀ x, p.eval (-x) = s * p.eval x) ∧ ∀ j ≤ n, ∀ x ∈ Icc (-1:ℝ) 1,
      |iteratedDeriv j (fun t => p.eval t) x-iteratedDeriv j f x| < e := by
  obtain ⟨p,hp⟩ := smooth_field_polynomial_approximation n f hf he
  have hsSq : s*s=1 := by rcases hs with h|h <;> norm_num [h]
  have hsAbs : |s|=1 := by rcases hs with h|h <;> norm_num [h]
  let q : ℝ[X] := C (1/2)*(p + C s * p.comp (-X))
  have hQ (x : ℝ) : q.eval x=(1/2)*(p.eval x+s*p.eval (-x)) := by
    simp [q,eval_comp]
  have hParityQ (x : ℝ) : q.eval (-x)=s*q.eval x := by
    rw [hQ,hQ,neg_neg]
    rcases hs with h|h <;> rw [h] <;> ring
  refine ⟨q,hParityQ,fun j hj x hx => ?_⟩
  have hPoly (q : ℝ[X]) : ContDiff ℝ j (fun x => q.eval x) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simpa only [eval_add] using hq.add hr
    | monomial n a => simpa only [eval_monomial] using contDiff_const.mul (contDiff_id.pow n)
  have hpDiff := hPoly p
  have hpNeg : ContDiff ℝ j (fun x => p.eval (-x)) := hpDiff.comp contDiff_id.neg
  have hfJ : ContDiff ℝ j f := shapeSmooth_of_order hf j
  have hfNeg : ContDiff ℝ j (fun x => f (-x)) := hfJ.comp contDiff_id.neg
  have hQder :
      iteratedDeriv j (fun x => q.eval x) x =
        (1/2)*(iteratedDeriv j (fun x => p.eval x) x+s*((-1:ℝ)^j*iteratedDeriv j (fun x => p.eval x) (-x))) := by
    rw [show (fun x => q.eval x)=(fun x => (1/2)*(p.eval x+s*p.eval (-x))) from funext hQ]
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_add hpDiff.contDiffAt (contDiff_const.mul hpNeg).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg j (fun t => p.eval t) x]
    rfl
  have hFder :
      iteratedDeriv j f x=(1/2)*(iteratedDeriv j f x+s*((-1:ℝ)^j*iteratedDeriv j f (-x))) := by
    have heq : (fun x => (1/2)*(f x+s*f (-x)))=f := by
      funext x
      rw [hParity x,←mul_assoc,hsSq,one_mul]
      ring
    conv_lhs => rw [←heq]
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_add hfJ.contDiffAt (contDiff_const.mul hfNeg).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg j f x]
    rfl
  have hNeg : -x ∈ Icc (-1:ℝ) 1 := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  let a := iteratedDeriv j (fun x => p.eval x) x-iteratedDeriv j f x
  let b := iteratedDeriv j (fun x => p.eval x) (-x)-iteratedDeriv j f (-x)
  have hA : |a| < e := hp j hj _ hx
  have hB : |b| < e := hp j hj _ hNeg
  have hErr :
      iteratedDeriv j (fun x => q.eval x) x-iteratedDeriv j f x=(1/2)*(a+s*((-1:ℝ)^j*b)) := by
    rw [hQder,hFder]
    dsimp only [a,b]
    ring
  rw [hErr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h := abs_add_le a (s*((-1:ℝ)^j*b))
  rw [abs_mul,hsAbs,one_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt (by linarith only [hA,hB])

theorem odd_field_odd_polynomial_approximation (n : ℕ) (f : ℝ→ℝ)
    (hf : ContDiff ℝ shapeSmoothOrder f) (hOdd : IsOddField f) {e : ℝ} (he : 0 < e) :
    ∃ p : ℝ[X], IsOddField (fun x => p.eval x) ∧ ∀ j ≤ n, ∀ x ∈ Icc (-1:ℝ) 1,
      |iteratedDeriv j (fun t => p.eval t) x-iteratedDeriv j f x| < e := by
  obtain ⟨p,hParity,hp⟩ := parity_field_polynomial_approximation n f hf
    (s:= -1) (.inr rfl) (fun x => by simpa using hOdd x) he
  exact ⟨p,fun x => by simpa using hParity x,hp⟩

#print axioms exists_polynomial_primitive_with_value
#print axioms smooth_field_polynomial_approximation
#print axioms parity_field_polynomial_approximation
#print axioms odd_field_odd_polynomial_approximation

end
end FeigenbaumTangency
