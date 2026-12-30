import NT.MathematicalPhysics.Aklt.Sphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset MeasureTheory
open scoped BigOperators

namespace AKLT

noncomputable def mixXZ (a b : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 ![a*x 0-b*x 2,x 1,b*x 0+a*x 2]

@[simp] theorem mixXZ_zero (a b : ℝ) (x : E3) :
    mixXZ a b x 0 = a*x 0-b*x 2 := rfl
@[simp] theorem mixXZ_one (a b : ℝ) (x : E3) : mixXZ a b x 1=x 1 := rfl
@[simp] theorem mixXZ_two (a b : ℝ) (x : E3) :
    mixXZ a b x 2 = b*x 0+a*x 2 := rfl

private theorem mixXZ_inverse (a b : ℝ) (h : a^2+b^2=1) (x : E3) :
    mixXZ a (-b) (mixXZ a b x)=x := by
  ext i
  fin_cases i
  · change mixXZ a (-b) (mixXZ a b x) 0=x 0
    simp only [mixXZ_zero,mixXZ_two]
    linear_combination (x 0)*h
  · change mixXZ a (-b) (mixXZ a b x) 1=x 1
    simp
  · change mixXZ a (-b) (mixXZ a b x) 2=x 2
    simp only [mixXZ_zero,mixXZ_two]
    linear_combination (x 2)*h

/-- An actual orthogonal rotation of the first and third axes. -/
noncomputable def rotateXZ (a b : ℝ) (h : a^2+b^2=1) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := mixXZ a b
  invFun := mixXZ a (-b)
  left_inv := mixXZ_inverse a b h
  right_inv x := by simpa only [neg_neg] using mixXZ_inverse a (-b) (by simpa using h) x
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' x := by
    change ‖mixXZ a b x‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three,mixXZ_zero,mixXZ_one,mixXZ_two]
    linear_combination ((x 0)^2+(x 2)^2)*h

def sxCoord (n : Sphere) : ℝ := direction n 0
def syCoord (n : Sphere) : ℝ := direction n 1
def szCoord (n : Sphere) : ℝ := direction n 2

theorem continuous_sxCoord : Continuous sxCoord := continuous_direction 0
theorem continuous_syCoord : Continuous syCoord := continuous_direction 1
theorem continuous_szCoord : Continuous szCoord := continuous_direction 2

theorem sphere_coord_identity (n : Sphere) : sxCoord n^2+syCoord n^2+szCoord n^2=1 := by
  simpa only [dot,Fin.sum_univ_three,pow_two,sxCoord,syCoord,szCoord] using direction_unit n

theorem sphere_integrable_continuous {E : Type*} [NormedAddCommGroup E] {f : Sphere → E}
    (hf : Continuous f) : Integrable f sphereUniform := by
  letI : CompactSpace Sphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:E3) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def heightMoment (p : ℕ) : ℝ := ∫ n : Sphere, szCoord n^p ∂sphereUniform
noncomputable def mixedMoment (p q : ℕ) : ℝ :=
  ∫ n : Sphere, szCoord n^p*sxCoord n^q ∂sphereUniform

theorem mixedMoment_y_eq (p q : ℕ) :
    (∫ n : Sphere, szCoord n^p*syCoord n^q ∂sphereUniform)=mixedMoment p q := by
  let e := coordinateIso (Equiv.swap (0:Fin 3) 1) (fun _ => 1) (by simp)
  have h := (sphereUniform_preserving e).integral_comp (restrictSphere e).measurableEmbedding
    (fun n => szCoord n^p*sxCoord n^q)
  change (∫ n : Sphere, szCoord (restrictSphere e n)^p*sxCoord (restrictSphere e n)^q
      ∂sphereUniform)=mixedMoment p q at h
  have hZ (n : Sphere) : szCoord (restrictSphere e n)=szCoord n := by
    change 1*n.val (Equiv.swap (0:Fin 3) 1 2)=n.val 2
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0)
      (by decide : (2:Fin 3)≠1),one_mul]
  have hX (n : Sphere) : sxCoord (restrictSphere e n)=syCoord n := by
    change 1*n.val (Equiv.swap (0:Fin 3) 1 0)=n.val 1
    rw [Equiv.swap_apply_left,one_mul]
  simpa only [hZ,hX] using h

/-- Rotational invariance expresses every shifted even moment by a
single height moment. The scale is exactly sqrt(1+t²). -/
theorem shifted_even_height (p : ℕ) (t : ℝ) :
    (∫ n : Sphere, (szCoord n+t*sxCoord n)^(2*p) ∂sphereUniform) =
      (1+t^2)^p*heightMoment (2*p) := by
  let T := Real.sqrt (1+t^2)
  have hT : 0<T := Real.sqrt_pos.2 (by positivity)
  have hT2 : T^2=1+t^2 := Real.sq_sqrt (by positivity)
  let a := 1/T
  let b := t/T
  have hab : a^2+b^2=1 := by
    dsimp [a,b]
    have he : 1+t^2 ≠ 0 := by positivity
    field_simp
    nlinarith only [hT2]
  let e := rotateXZ a b hab
  let m := restrictSphere e
  have hrot (n : Sphere) : szCoord n+t*sxCoord n = T*szCoord (m n) := by
    change szCoord n+t*sxCoord n = T*(b*sxCoord n+a*szCoord n)
    dsimp [a,b]
    field_simp; ring
  calc
    _ = ∫ n : Sphere, (T*szCoord (m n))^(2*p) ∂sphereUniform := by simp_rw [hrot]
    _ = T^(2*p)*heightMoment (2*p) := by
      simp only [mul_pow,integral_const_mul,heightMoment]
      congr 1
      exact (sphereUniform_preserving e).integral_comp m.measurableEmbedding (fun n => szCoord n^(2*p))
    _ = _ := by rw [pow_mul,hT2]

noncomputable def shiftedPolynomial (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (n+1),
    Polynomial.C ((n.choose k:ℝ)*mixedMoment (n-k) k)*Polynomial.X^k

theorem shiftedPolynomial_eval (n : ℕ) (t : ℝ) :
    (shiftedPolynomial n).eval t =
      ∫ x : Sphere, (szCoord x+t*sxCoord x)^n ∂sphereUniform := by
  have he (x : Sphere) : (szCoord x+t*sxCoord x)^n =
      ∑ k ∈ range (n+1), (t*sxCoord x)^k*szCoord x^(n-k)*(n.choose k:ℝ) := by
    rw [add_comm,add_pow]
  simp_rw [he]
  have hi (k : ℕ) : Integrable
      (fun x : Sphere => (t*sxCoord x)^k*szCoord x^(n-k)*(n.choose k:ℝ)) sphereUniform :=
    sphere_integrable_continuous ((((continuous_const.mul continuous_sxCoord).pow k).mul
        (continuous_szCoord.pow (n-k))).mul continuous_const)
  rw [integral_finset_sum _ (fun k _ => hi k)]
  simp only [shiftedPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X_pow]
  apply sum_congr rfl
  intro k _
  have he' (x : Sphere) :
      (t*sxCoord x)^k*szCoord x^(n-k)*(n.choose k:ℝ) =
      ((n.choose k:ℝ)*t^k)*(szCoord x^(n-k)*sxCoord x^k) := by
    rw [mul_pow]
    ring
  simp_rw [he',integral_const_mul,mixedMoment]
  ring

theorem shiftedPolynomial_coeff (n k : ℕ) (hk : k≤n) :
    (shiftedPolynomial n).coeff k = (n.choose k:ℝ)*mixedMoment (n-k) k := by
  simp only [shiftedPolynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_range,
    Nat.lt_succ_iff,hk,if_true]

theorem evenBinomial_coeff_two (n : ℕ) :
    ((1+Polynomial.X^2)^n : Polynomial ℝ).coeff 2 = n := by
  by_cases h : n=0
  · subst n
    simp [Polynomial.coeff_one]
  · rw [add_comm,add_pow]
    simp only [one_pow,mul_one,←pow_mul,Polynomial.finset_sum_coeff,
      ←Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,
      ite_mul,one_mul,zero_mul]
    have hk (k : ℕ) : (2=2*k) ↔ k=1 := by omega
    simp_rw [hk,Finset.sum_ite_eq',mem_range,Nat.lt_succ_iff,
      (show 1≤n by omega),if_true,Nat.choose_one_right]

/-- The t² coefficient gives the exact mixed even moment recurrence. -/
theorem mixedMoment_two (p : ℕ) :
    (2*(p:ℝ)+1)*mixedMoment (2*p) 2 = heightMoment (2*(p+1)) := by
  have hpoly : shiftedPolynomial (2*(p+1)) =
      Polynomial.C (heightMoment (2*(p+1)))*(1+Polynomial.X^2)^(p+1) := by
    apply Polynomial.funext
    intro t
    rw [shiftedPolynomial_eval,shifted_even_height]
    simp [mul_comm]
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff 2) hpoly
  change (shiftedPolynomial (2*(p+1))).coeff 2 =
    (Polynomial.C (heightMoment (2*(p+1)))*(1+Polynomial.X^2)^(p+1)).coeff 2 at hc
  rw [shiftedPolynomial_coeff _ _ (by omega),Polynomial.coeff_C_mul,evenBinomial_coeff_two] at hc
  rw [show 2*(p+1)-2=2*p by omega,Nat.cast_choose_two] at hc
  push_cast at hc
  have hcancel : (p:ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hcancel
  linear_combination hc

/-- Rotational symmetry in the two transverse coordinates lets the
sphere equation determine the height moments recursively. -/
theorem sphereMoment_recurrence (p : ℕ) :
    heightMoment (2*p) = heightMoment (2*(p+1))+2*mixedMoment (2*p) 2 := by
  have hpoint (n : Sphere) : szCoord n^(2*p) =
      szCoord n^(2*(p+1))+szCoord n^(2*p)*sxCoord n^2+
        szCoord n^(2*p)*syCoord n^2 := by
    rw [show 2*(p+1)=2*p+2 by omega,pow_add]
    linear_combination (-szCoord n^(2*p)) * sphere_coord_identity n
  change (∫ n : Sphere, szCoord n^(2*p) ∂sphereUniform) = _
  rw [integral_congr_ae (ae_of_all sphereUniform hpoint)]
  let Z (n : Sphere) := szCoord n^(2*(p+1))
  let X (n : Sphere) := szCoord n^(2*p)*sxCoord n^2
  let Y (n : Sphere) := szCoord n^(2*p)*syCoord n^2
  have hz : Integrable Z sphereUniform := sphere_integrable_continuous (continuous_szCoord.pow _)
  have hx : Integrable X sphereUniform := sphere_integrable_continuous
    ((continuous_szCoord.pow (2*p)).mul (continuous_sxCoord.pow 2))
  have hy : Integrable Y sphereUniform := sphere_integrable_continuous
    ((continuous_szCoord.pow (2*p)).mul (continuous_syCoord.pow 2))
  change (∫ n : Sphere, (Z+X) n+Y n ∂sphereUniform) = _
  rw [integral_add (hz.add hx) hy]
  rw [show (∫ n : Sphere, (Z+X) n ∂sphereUniform) =
    (∫ n : Sphere, Z n ∂sphereUniform)+(∫ n : Sphere, X n ∂sphereUniform) from integral_add hz hx]
  change heightMoment (2*(p+1))+mixedMoment (2*p) 2+
    (∫ n : Sphere, szCoord n^(2*p)*syCoord n^2 ∂sphereUniform) = _
  rw [mixedMoment_y_eq]
  ring

theorem heightMoment_even (p : ℕ) : heightMoment (2*p) = 1/(2*(p:ℝ)+1) := by
  induction p with
  | zero => simp [heightMoment]
  | succ p ih =>
    have he := sphereMoment_recurrence p
    rw [ih] at he
    have hm := mixedMoment_two p
    have hne : (2*(p:ℝ)+1) ≠ 0 := by positivity
    have h₁ : (2*(p:ℝ)+1)*((1:ℝ)/(2*(p:ℝ)+1)) = 1 := by field_simp
    have h₂ : (2*(p:ℝ)+3)*heightMoment (2*(p+1)) = 1 := by
      linear_combination -(2*(p:ℝ)+1)*he-2*hm+h₁
    rw [Nat.cast_succ,show 2*((p:ℝ)+1)+1=2*(p:ℝ)+3 by ring]
    exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact h₂)

#print axioms shifted_even_height
#print axioms heightMoment_even

end AKLT
