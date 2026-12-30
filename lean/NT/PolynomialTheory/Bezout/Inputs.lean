import NT.PolynomialTheory.Bezout.Statement
import NT.PolynomialTheory.Bezout.Arithmetic

open Polynomial

namespace FiskBezout

noncomputable def qform (a b c d e : ℝ) : BiPoly :=
  monomial 2 1 + monomial 1 (C a+monomial 1 b) +
    monomial 0 (C c+monomial 1 d+monomial 2 e)

theorem qform_expansion (a b c d e : ℝ) :
    qform a b c d e = X^2 + C (C a + C b * X) * X + C (C c + C d * X + C e * X^2) := by
  simp only [qform,← C_mul_X_pow_eq_monomial,pow_one,pow_zero,mul_one,Polynomial.C_1,one_mul]

noncomputable def fp : BiPoly := qform 6 10 5 30 9
noncomputable def gp : BiPoly := qform 11 10 14 39 9

theorem qform_xdegree (a b c d e : ℝ) :
    (qform a b c d e).natDegree = 2 := by
  rw [qform_expansion]
  compute_degree!

theorem qform_coeff_above (a b c d e : ℝ) {i j : ℕ} (h : 2 < i+j) :
    coeffXY (qform a b c d e) i j = 0 := by
  by_cases hi : i ≤ 2
  · interval_cases i
    · have hj₀ : j ≠ 0 := by omega
      have hj₁ : j ≠ 1 := by omega
      have hj₂ : j ≠ 2 := by omega
      simp [coeffXY,qform,coeff_add,coeff_monomial,coeff_C,hj₀,hj₁,hj₂,Ne.symm hj₁,Ne.symm hj₂]
    · have hj₀ : j ≠ 0 := by omega
      have hj₁ : j ≠ 1 := by omega
      simp [coeffXY,qform,coeff_add,coeff_monomial,coeff_C,hj₀,hj₁,Ne.symm hj₁]
    · have hj₀ : j ≠ 0 := by omega
      simp [coeffXY,qform,coeff_add,coeff_monomial,coeff_one,hj₀]
  · unfold coeffXY
    have hz : (qform a b c d e).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [qform_xdegree]; omega)
    rw [hz,coeff_zero]

theorem qform_coeff_top (a b c d e : ℝ) : coeffXY (qform a b c d e) 2 0 = 1 := by
  simp [coeffXY,qform,coeff_add,coeff_monomial]

theorem qform_coeff_positive {a b c d e : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) {i j : ℕ} (h : i+j≤2) : 0<coeffXY (qform a b c d e) i j := by
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> (try omega) <;>
    simp [coeffXY,qform,coeff_add,coeff_monomial,coeff_C,ha,hb,hc,hd,he]

theorem qform_totalDegree (a b c d e : ℝ) : exactTotalDegree (qform a b c d e) 2 := by
  refine ⟨fun _ _ h => qform_coeff_above _ _ _ _ _ h, ⟨2,0,rfl,?_⟩⟩
  rw [qform_coeff_top]
  norm_num

private theorem quad_splits (a b c : ℝ) (ha : a ≠ 0) (hd : 0 ≤ b^2-4*a*c) :
    (C a*X^2+C b*X+C c : RPoly).Splits := by
  let r := Real.sqrt (b^2-4*a*c)
  let u := (b+r)/(2*a)
  let v := (b-r)/(2*a)
  have h₁ : a*(u+v)=b := by
    dsimp [u,v]
    field_simp [ha]
    ring
  have h₂ : a*(u*v)=c := by
    have hr : r^2=b^2-4*a*c := Real.sq_sqrt hd
    dsimp only [u,v]
    field_simp [ha]
    nlinarith only [hr]
  have h₁' := congrArg (Polynomial.C : ℝ →+* RPoly) h₁
  have h₂' := congrArg (Polynomial.C : ℝ →+* RPoly) h₂
  simp only [map_mul,map_add] at h₁' h₂'
  have hfactor : (C a*X^2+C b*X+C c : RPoly) = C a*(X+C u)*(X+C v) := by
    linear_combination -h₁'*X-h₂'
  rw [hfactor]
  exact ((Splits.C a).mul (Splits.X_add_C u)).mul (Splits.X_add_C v)

theorem qform_fixedY (a b c d e t : ℝ) :
    fixedY (qform a b c d e) t = X^2+C (a+b*t)*X+C (c+d*t+e*t^2) := by
  rw [qform_expansion]
  simp [fixedY,Polynomial.coe_evalRingHom,map_add,map_mul,map_pow]

theorem qform_fixedX (a b c d e t : ℝ) :
    fixedX (qform a b c d e) t = C e*X^2+C (b*t+d)*X+C (t^2+a*t+c) := by
  rw [qform_expansion]
  simp [fixedX,map_add,map_mul,map_pow]
  ring

theorem fp_slices (t : ℝ) : (fixedY fp t).Splits ∧ (fixedX fp t).Splits := by
  unfold fp
  rw [qform_fixedY,qform_fixedX]
  constructor
  · simpa only [map_one,one_mul] using quad_splits 1 (6+10*t) (5+30*t+9*t^2) (by norm_num)
      (by nlinarith [sq_nonneg t])
  · exact quad_splits 9 (10*t+30) (t^2+6*t+5) (by norm_num)
      (by nlinarith [sq_nonneg (t+3)])

theorem gp_slices (t : ℝ) : (fixedY gp t).Splits ∧ (fixedX gp t).Splits := by
  unfold gp
  rw [qform_fixedY,qform_fixedX]
  constructor
  · simpa only [map_one,one_mul] using quad_splits 1 (11+10*t) (14+39*t+9*t^2) (by norm_num)
      (by nlinarith [sq_nonneg (t+1/2)])
  · exact quad_splits 9 (10*t+39) (t^2+11*t+14) (by norm_num)
      (by nlinarith [sq_nonneg (t+3)])

theorem fp_qualifies : PPos2 fp :=
  ⟨fp_slices,2,qform_totalDegree _ _ _ _ _,fun _ _ h =>
    qform_coeff_positive (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h⟩

theorem gp_qualifies : PPos2 gp :=
  ⟨gp_slices,2,qform_totalDegree _ _ _ _ _,fun _ _ h =>
    qform_coeff_positive (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h⟩

theorem qform_eval (a b c d e : ℝ) (x y : ℂ) :
    evalXY (qform a b c d e) x y =
      x^2+((a : ℂ)+(b : ℂ)*y)*x+(c : ℂ)+(d : ℂ)*y+(e : ℂ)*y^2 := by
  simp only [evalXY,qform,eval₂_add,eval₂_monomial,eval₂_C,coe_eval₂RingHom,
    pow_zero,pow_one,one_mul,mul_one,map_one,Complex.ofRealHom_eq_coe]
  ring

theorem fp_eval (x y : ℂ) : evalXY fp x y = f x y := by
  rw [fp,qform_eval]
  norm_num [f] <;> ring

theorem gp_eval (x y : ℂ) : evalXY gp x y = g x y := by
  rw [gp,qform_eval]
  norm_num [g] <;> ring

theorem actual_stability {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    evalXY fp x y ≠ 0 ∧ evalXY gp x y ≠ 0 := by
  rw [fp_eval,gp_eval]
  exact inputs_stable x y hx hy

end FiskBezout
