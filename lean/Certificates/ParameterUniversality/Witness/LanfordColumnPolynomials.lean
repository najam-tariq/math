import Witness.LanfordWienerPolynomialOps

namespace FeigenbaumTangency

open Polynomial Set Filter Function
open scoped Polynomial BigOperators
noncomputable section

def lanfordPolynomialZ (X₀ : ℚ[X]) : ℚ[X] := C (2/5)*(X₀-1)

def lanfordPolynomialSquareAt (H X₀ : ℚ[X]) : ℚ[X] :=
  1-X₀*H.comp (lanfordPolynomialZ X₀)

def lanfordPolynomialSquareTangent (H X₀ η ξ : ℚ[X]) : ℚ[X] :=
  -(X₀*(η.comp (lanfordPolynomialZ X₀)+C (2/5)*(H.derivative.comp (lanfordPolynomialZ X₀)*ξ))+
    ξ*H.comp (lanfordPolynomialZ X₀))

/-- The polynomial numerator of the return tangent, for
any finite coefficient direction. The quotient uses the
same fixed normalized linear factor as the nonlinear map. -/
def lanfordPolynomialTangentNumerator (H η : ℚ[X]) : ℚ[X] :=
  let a := H.coeff 0-1
  let da := η.coeff 0
  let X₁ := C (a*a)*lanfordCenteredInput
  let ξ₁ := C (2*a*da)*lanfordCenteredInput
  let B := lanfordPolynomialSquareAt H X₁
  let dB := lanfordPolynomialSquareTangent H X₁ η ξ₁
  let X₂ := B*B
  let ξ₂ := B*dB+dB*B
  let C₀ := lanfordPolynomialSquareAt H X₂
  let dC := lanfordPolynomialSquareTangent H X₂ η ξ₂
  C a⁻¹*dC+C (-da/a^2)*C₀

/-- Unit column in the weighted space. Its unweighted
constant coefficient is one tenth. -/
def lanfordPolynomialUnitDirection (j : ℕ) : ℚ[X] :=
  Polynomial.monomial j (if j=0 then 1/10 else 1)

def lanfordCenterHPolynomial : ℚ[X] := lanfordListPolynomial lanfordCenterFactoredRat

theorem lanfordPolynomialTangentNumerator_root (H η : ℚ[X]) (ha : H.coeff 0-1≠0) :
    IsRoot (lanfordPolynomialTangentNumerator H η) (-(2:ℚ)/5) := by
  let a := H.coeff 0-1
  let da := η.coeff 0
  have hA : lanfordCenteredInput.eval (-(2:ℚ)/5)=0 := by norm_num [lanfordCenteredInput]
  change (lanfordPolynomialTangentNumerator H η).eval (-(2:ℚ)/5)=0
  simp only [lanfordPolynomialTangentNumerator,lanfordPolynomialSquareTangent,
    lanfordPolynomialSquareAt,lanfordPolynomialZ,eval_add,eval_mul,eval_sub,eval_C,eval_one,
    eval_neg,eval_comp,hA,mul_zero,zero_mul,add_zero,mul_one,one_mul,sub_self,
    sub_zero,←coeff_zero_eq_eval_zero,neg_zero]
  change a⁻¹*(-da)+(-da/a^2)*(1-H.coeff 0)=0
  have hh : 1-H.coeff 0= -a := by dsimp [a]; ring
  rw [hh]
  have hne : a≠0 := ha
  field_simp [hne]
  ring

theorem exists_lanfordPolynomialTangentQuotient (H η : ℚ[X]) (ha : H.coeff 0-1≠0) :
    ∃ Q : ℚ[X], lanfordCenteredInput*Q=lanfordPolynomialTangentNumerator H η := by
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr (lanfordPolynomialTangentNumerator_root H η ha)
  refine ⟨C (2/5)*P,?_⟩
  rw [←mul_assoc,hP]
  congr 1
  rw [lanfordCenteredInput,add_mul,mul_right_comm,←C_mul]
  norm_num
  ring

/-- Exact functor from rational polynomials into the
real Wiener coefficient space. -/
def lanfordRatWiener (p : ℚ[X]) : WienerCoeffs :=
  wienerPolynomial (p.map (Rat.castHom ℝ))

@[simp] theorem lanfordRatWiener_apply (p : ℚ[X]) (n : ℕ) :
    lanfordRatWiener p n=(↑(p.coeff n):ℝ) := by
  rw [lanfordRatWiener,wienerPolynomial_apply,coeff_map]
  rfl

@[simp] theorem lanfordRatWiener_C (a : ℚ) :
    lanfordRatWiener (C a)=wienerConst (a:ℝ) := by
  simp [lanfordRatWiener]

@[simp] theorem lanfordRatWiener_X :
    lanfordRatWiener (X:ℚ[X])=wienerX := by simp [lanfordRatWiener]

@[simp] theorem lanfordRatWiener_one :
    lanfordRatWiener (1:ℚ[X])=wienerConst 1 := by simp [lanfordRatWiener]

@[simp] theorem lanfordRatWiener_add (p q : ℚ[X]) :
    lanfordRatWiener (p+q)=lanfordRatWiener p+lanfordRatWiener q := by simp [lanfordRatWiener]

@[simp] theorem lanfordRatWiener_sub (p q : ℚ[X]) :
    lanfordRatWiener (p-q)=lanfordRatWiener p-lanfordRatWiener q := by simp [lanfordRatWiener]

@[simp] theorem lanfordRatWiener_neg (p : ℚ[X]) :
    lanfordRatWiener (-p)= -lanfordRatWiener p := by simp [lanfordRatWiener]

@[simp] theorem lanfordRatWiener_mul (p q : ℚ[X]) :
    lanfordRatWiener (p*q)=wienerMul (lanfordRatWiener p) (lanfordRatWiener q) := by simp [lanfordRatWiener]

theorem lanfordRatWiener_C_mul (a : ℚ) (p : ℚ[X]) :
    lanfordRatWiener (C a*p)=(a:ℝ) • lanfordRatWiener p := by
  simp only [lanfordRatWiener,Polynomial.map_mul,Polynomial.map_C,wienerPolynomial_C_mul,Rat.coe_castHom]

@[simp] theorem lanfordRatWiener_comp (p q : ℚ[X]) :
    lanfordRatWiener (p.comp q)=wienerComp (lanfordRatWiener p) (lanfordRatWiener q) := by
  simp [lanfordRatWiener,Polynomial.map_comp,wienerPolynomial_comp]

@[simp] theorem lanfordRatWiener_derivative_comp (p q : ℚ[X]) :
    lanfordRatWiener (p.derivative.comp q)=wienerCompInnerDerivative (lanfordRatWiener p) (lanfordRatWiener q) := by
  simp only [lanfordRatWiener,Polynomial.map_comp,←Polynomial.derivative_map,
    ←wienerPolynomial_comp_derivative]

theorem lanfordRatWiener_input :
    lanfordRatWiener lanfordCenteredInput=lanfordWienerInput := by
  rw [lanfordCenteredInput,lanfordRatWiener_add,lanfordRatWiener_one,lanfordRatWiener_C_mul,lanfordRatWiener_X]
  unfold lanfordWienerInput wienerLine
  rw [wienerMonomial_smul,mul_one]
  norm_num

theorem lanfordRatWiener_Z (X₀ : ℚ[X]) :
    lanfordRatWiener (lanfordPolynomialZ X₀)=lanfordWienerZ (lanfordRatWiener X₀) := by
  simp only [lanfordPolynomialZ,lanfordWienerZ,lanfordRatWiener_C_mul,lanfordRatWiener_sub,
    lanfordRatWiener_one,Rat.cast_div,Rat.cast_ofNat]

theorem lanfordRatWiener_squareAt (H X₀ : ℚ[X]) :
    lanfordRatWiener (lanfordPolynomialSquareAt H X₀)=
      lanfordWienerSquareAt (lanfordRatWiener H) (lanfordRatWiener X₀) := by
  simp only [lanfordPolynomialSquareAt,lanfordWienerSquareAt,lanfordRatWiener_sub,lanfordRatWiener_one,
    lanfordRatWiener_mul,lanfordRatWiener_comp,lanfordRatWiener_Z,lanfordWienerZ]

@[simp] theorem wienerMul_const_left (a : ℝ) (v : WienerCoeffs) :
    wienerMul (wienerConst a) v=a • v := by
  have h : wienerConst a=a • wienerConst 1 := by rw [wienerMonomial_smul,mul_one]
  rw [h,wienerMul_smul_left,wienerMul_one_left]

@[simp] theorem lanfordRatWiener_derivative_eval (H : ℚ[X]) (Z : WienerCoeffs) :
    wienerComp (lanfordRatWiener H.derivative) Z = wienerCompInnerDerivative (lanfordRatWiener H) Z := by
  unfold wienerComp wienerCompInnerDerivative
  apply tsum_congr
  intro n
  simp only [lanfordRatWiener_apply,coeff_derivative,Rat.cast_mul,Rat.cast_natCast]
  congr 1
  push_cast
  ring

theorem lanfordRatWiener_squareTangent (H X₀ η ξ : ℚ[X]) :
    lanfordRatWiener (lanfordPolynomialSquareTangent H X₀ η ξ)=
      lanfordWienerSquareTangent (lanfordRatWiener H) (lanfordRatWiener X₀)
        (lanfordRatWiener η) (lanfordRatWiener ξ) := by
  simp only [lanfordPolynomialSquareTangent,lanfordWienerSquareTangent,lanfordRatWiener_neg,
    lanfordRatWiener_add,lanfordRatWiener_mul,lanfordRatWiener_C,wienerMul_const_left,
    lanfordRatWiener_comp,lanfordRatWiener_derivative_eval,lanfordRatWiener_Z,Rat.cast_div,Rat.cast_ofNat]

theorem lanfordRatWiener_divide {P Q : ℚ[X]} (h : lanfordCenteredInput*Q=P) :
    lanfordWienerDivide (lanfordRatWiener P)=lanfordRatWiener Q := by
  apply lanfordWienerDivide_polynomial
  rw [←h,Polynomial.map_mul]
  congr 1
  simp [lanfordCenteredInput]

/-- The polynomial tangent is exactly the actual Wiener
tangent, not a finite approximation to it. -/
theorem lanfordWienerReturnTangent_polynomial (H η Q : ℚ[X])
    (h : lanfordCenteredInput*Q=lanfordPolynomialTangentNumerator H η) :
    lanfordWienerReturnTangent (lanfordRatWiener H) (lanfordRatWiener η)=lanfordRatWiener Q := by
  rw [←lanfordRatWiener_divide h]
  apply congrArg lanfordWienerDivide
  simp only [lanfordWienerReturnTangent,lanfordPolynomialTangentNumerator,lanfordWienerScale,
    lanfordWienerX1,lanfordWienerB,lanfordWienerX2,
    lanfordRatWiener_add,lanfordRatWiener_C,wienerMul_const_left,lanfordRatWiener_squareAt,
    lanfordRatWiener_squareTangent,lanfordRatWiener_mul,lanfordRatWiener_apply,lanfordRatWiener_input,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_inv,Rat.cast_neg,Rat.cast_div,
    Rat.cast_pow,pow_two]

#print axioms exists_lanfordPolynomialTangentQuotient
#print axioms lanfordWienerReturnTangent_polynomial

end
end FeigenbaumTangency
