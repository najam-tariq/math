import NT.MathematicalPhysics.Aklt.SphereHeight
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open MeasureTheory
open scoped BigOperators Interval

namespace AKLT

theorem heightMoment_odd (p : ℕ) : heightMoment (2*p+1) = 0 := by
  let e := coordinateIso (Equiv.refl (Fin 3)) (fun i => if i=2 then -1 else 1) (fun j => by
    by_cases h : j=2 <;> simp [h])
  have hz (n : Sphere) : szCoord (restrictSphere e n) = -szCoord n := by
    change (if (2:Fin 3)=2 then (-1:ℝ) else 1)*n.val 2 = -n.val 2
    simp
  have h := (sphereUniform_preserving e).integral_comp (restrictSphere e).measurableEmbedding
    (fun n => szCoord n^(2*p+1))
  change (∫ n : Sphere, szCoord (restrictSphere e n)^(2*p+1) ∂sphereUniform) =
      heightMoment (2*p+1) at h
  simp_rw [hz,show ∀ a : ℝ, (-a)^(2*p+1) = -(a^(2*p+1)) by
    intro a; rw [pow_succ,pow_succ,pow_mul,pow_mul,neg_sq,mul_neg],
    integral_neg] at h
  change -heightMoment (2*p+1) = heightMoment (2*p+1) at h
  linarith only [h]

theorem heightMoment_eq_interval (k : ℕ) :
    heightMoment k = (∫ x in (-1:ℝ)..1, x^k)/2 := by
  rw [integral_pow]
  obtain ⟨p,rfl|rfl⟩ : ∃ p : ℕ, k=2*p ∨ k=2*p+1 := ⟨k/2,by omega⟩
  · have hn : (-1:ℝ)^(2*p+1) = -1 := by
      rw [pow_succ,pow_mul]
      norm_num
    rw [heightMoment_even,hn,one_pow]
    push_cast
    ring
  · rw [heightMoment_odd,show 2*p+1+1=2*(p+1) by omega,pow_mul]
    norm_num

/-- The height has the uniform-interval moments on the actual
normalized sphere law. This equality is for every polynomial,
without assuming an area element in spherical coordinates. -/
theorem sphere_height_polynomial (P : Polynomial ℝ) :
    (∫ n : Sphere, P.eval (szCoord n) ∂sphereUniform) =
      (∫ x in (-1:ℝ)..1, P.eval x)/2 := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [Polynomial.eval_add]
    have hi (p : Polynomial ℝ) : Integrable (fun n : Sphere => p.eval (szCoord n)) sphereUniform :=
      sphere_integrable_continuous (p.continuous.comp continuous_szCoord)
    rw [integral_add (hi a) (hi b),
      intervalIntegral.integral_add (a.continuous.intervalIntegrable _ _) (b.continuous.intervalIntegrable _ _),
      ha,hb]
    ring
  | monomial k a =>
    simp only [Polynomial.eval_monomial,integral_const_mul,intervalIntegral.integral_const_mul]
    change a*heightMoment k = _
    rw [heightMoment_eq_interval]
    ring

noncomputable def height01 (n : Sphere) : ℝ := (1+szCoord n)/2

theorem height01_mem (n : Sphere) : height01 n ∈ Set.Icc (0:ℝ) 1 := by
  have hh := abs_le.mp (component_bound_unit (direction_unit n) 2)
  change -1 ≤ szCoord n ∧ szCoord n ≤ 1 at hh
  exact ⟨by unfold height01; linarith only [hh.1],by unfold height01; linarith only [hh.2]⟩

theorem continuous_height01 : Continuous height01 :=
  (continuous_const.add continuous_szCoord).div_const _

/-- The rescaled height has all polynomial integrals of uniform
Lebesgue measure on [0,1]. -/
theorem sphere_height01_polynomial (P : Polynomial ℝ) :
    (∫ n : Sphere, P.eval (height01 n) ∂sphereUniform) = ∫ t in (0:ℝ)..1, P.eval t := by
  have h := sphere_height_polynomial
    (P.comp (Polynomial.C (1/2:ℝ)*Polynomial.X+Polynomial.C (1/2:ℝ)))
  simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X] at h
  have hEq (t : ℝ) : (1/2:ℝ)*t+1/2=(1+t)/2 := by ring
  have hf := intervalIntegral.integral_comp_mul_add (fun x => P.eval x)
    (a:=(-1:ℝ)) (b:=1) (c:=1/2) (by norm_num) (1/2)
  norm_num [smul_eq_mul] at hf
  rw [hf] at h
  simpa only [hEq,height01,mul_div_cancel_left₀ _ (show (2:ℝ)≠0 by norm_num)] using h

/-- Integer beta integral used by the diagonal coherent-state entries. -/
theorem integer_beta (a b : ℕ) :
    (∫ t in (0:ℝ)..1, t^a*(1-t)^b) = ((a.factorial:ℝ)*b.factorial)/(a+b+1).factorial := by
  let F : ℝ := ∫ t in (0:ℝ)..1, t^a*(1-t)^b
  have hβ : Complex.betaIntegral ((a:ℂ)+1) ((b:ℂ)+1) = Complex.ofReal F := by
    unfold Complex.betaIntegral
    simp only [add_sub_cancel_right,Complex.cpow_natCast]
    have he (t : ℝ) : (t:ℂ)^a*(1-(t:ℂ))^b = Complex.ofReal (t^a*(1-t)^b) := by
      push_cast
      rfl
    simp_rw [he]
    exact intervalIntegral.integral_ofReal
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(a:ℂ)+1) (t:=(b:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  rw [Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,hβ,
    show (a:ℂ)+1+((b:ℂ)+1)=((a+b+1:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at h
  have hReal :
      Complex.ofReal ((a.factorial:ℝ)*b.factorial) =
      Complex.ofReal (((a+b+1).factorial:ℝ)*F) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_natCast] using h
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact (Complex.ofReal_injective hReal).symm

noncomputable def sphereBeta (a b : ℕ) : ℝ :=
  ∫ n : Sphere, height01 n^a*(1-height01 n)^b ∂sphereUniform

theorem sphereBeta_value (a b : ℕ) :
    sphereBeta a b = ((a.factorial:ℝ)*b.factorial)/(a+b+1).factorial := by
  have h := sphere_height01_polynomial ((Polynomial.X:Polynomial ℝ)^a*(1-Polynomial.X)^b)
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_X] at h
  exact h.trans (integer_beta a b)

theorem coherent_diagonal_integral (z i : ℕ) (hi : i≤z) :
    (z.choose i:ℝ)*sphereBeta i (z-i) = 1/((z:ℝ)+1) := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  have hr : (z.choose i:ℝ)*(i.factorial:ℝ)*((z-i).factorial:ℝ) = z.factorial := by
    exact_mod_cast h
  rw [sphereBeta_value,Nat.add_sub_cancel' hi,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  calc
    _ = ((z.choose i:ℝ)*(i.factorial:ℝ)*((z-i).factorial:ℝ)) /
        (((z:ℝ)+1)*z.factorial) := by ring
    _ = _ := by rw [hr,mul_comm ((z:ℝ)+1),div_mul_eq_div_div,
        div_self (by positivity)]

#print axioms heightMoment_odd
#print axioms sphere_height01_polynomial
#print axioms sphereBeta_value
#print axioms coherent_diagonal_integral

end AKLT
