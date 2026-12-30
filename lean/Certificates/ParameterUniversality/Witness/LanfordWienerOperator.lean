import Witness.LanfordWienerDomain
import Witness.LanfordBranchAssembly

namespace FeigenbaumTangency

open scoped ENNReal NNReal BigOperators
open Set Filter Function
noncomputable section

def lanfordWienerNumerator (H : WienerCoeffs) : WienerCoeffs :=
  wienerConst 1+(lanfordWienerScale H)⁻¹ • lanfordWienerSquareAt H (lanfordWienerX2 H)

def lanfordWienerReturn (H : WienerCoeffs) : WienerCoeffs :=
  lanfordWienerDivide (lanfordWienerNumerator H)

def lanfordWienerSquaredEval (H : WienerCoeffs) (x : ℝ) : ℝ :=
  1-x*wienerEval ((x-1)/(5/2)) H

def lanfordWienerRealMap (H : WienerCoeffs) (x : ℝ) : ℝ :=
  lanfordWienerSquaredEval H (x^2)

theorem wienerEval_line {z : ℝ} (hz : |z|≤1) (b c : ℝ) :
    wienerEval z (wienerLine b c)=b+c*z := by
  rw [wienerLine,wienerEval_add hz,wienerEval_monomial,wienerEval_monomial,pow_zero,pow_one,mul_one]

theorem lanfordWienerSquareAt_eval {H X : WienerCoeffs} {z : ℝ} (hz : |z|≤1)
    (hX : ‖lanfordWienerZ X‖≤1) :
    wienerEval z (lanfordWienerSquareAt H X)=lanfordWienerSquaredEval H (wienerEval z X) := by
  unfold lanfordWienerSquareAt lanfordWienerSquaredEval
  rw [wienerEval_sub hz,wienerEval_monomial,pow_zero,mul_one,wienerEval_mul hz]
  change 1-wienerEval z X*wienerEval z (wienerComp H (lanfordWienerZ X))=_
  rw [wienerEval_comp hz _ _ hX]
  have hZ : wienerEval z (lanfordWienerZ X)=(wienerEval z X-1)/(5/2) := by
    rw [lanfordWienerZ,wienerEval_smul hz,wienerEval_sub hz,wienerEval_monomial,pow_zero,mul_one]
    ring
  rw [hZ]

/-- Evaluation of the bounded coefficient operator agrees
with the actual two consecutive odd-variable tree arguments. -/
theorem lanfordWienerNumerator_eval {H : WienerCoeffs} (D : LanfordWienerDomain H)
    {z : ℝ} (hz : |z|≤1) :
    let a := lanfordWienerScale H
    let x := 1+(5/2)*z
    wienerEval z (lanfordWienerNumerator H) =
      1+lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H (a^2*x))^2)/a := by
  have hI : wienerEval z (lanfordWienerX1 H)=(lanfordWienerScale H)^2*(1+(5/2)*z) := by
    rw [lanfordWienerX1,wienerEval_smul hz,lanfordWienerInput,wienerEval_line hz]
  have hB : wienerEval z (lanfordWienerB H) =
      lanfordWienerSquaredEval H ((lanfordWienerScale H)^2*(1+(5/2)*z)) := by
    rw [lanfordWienerB,lanfordWienerSquareAt_eval hz
      (D.first_argument_norm.trans (by norm_num)),hI]
  have hX₂ : wienerEval z (lanfordWienerX2 H) =
      (lanfordWienerSquaredEval H ((lanfordWienerScale H)^2*(1+(5/2)*z)))^2 := by
    rw [lanfordWienerX2,wienerEval_mul hz,hB]
    ring
  rw [lanfordWienerNumerator,wienerEval_add hz,wienerEval_monomial,pow_zero,mul_one,
    wienerEval_smul hz,lanfordWienerSquareAt_eval hz
      (D.second_argument_norm.trans (by norm_num)),hX₂]
  dsimp
  ring

theorem lanfordWienerNumerator_root {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    wienerEval (-((2:ℝ)/5)) (lanfordWienerNumerator H)=0 := by
  have hh := lanfordWienerNumerator_eval D (z:=-(2:ℝ)/5) (by norm_num)
  have h0 : lanfordWienerSquaredEval H 0=1 := by simp [lanfordWienerSquaredEval]
  have h1 : lanfordWienerSquaredEval H 1= -lanfordWienerScale H := by
    simp [lanfordWienerSquaredEval,lanfordWienerScale,wienerEval_zero_arg]
  have ha : lanfordWienerScale H≠0 := by have hh := D.scale_interval.1; linarith only [hh]
  dsimp only at hh
  simp only [neg_div] at hh
  rw [hh,show (1:ℝ)+(5/2)*(-((2:ℝ)/5))=0 by norm_num,mul_zero,h0,one_pow,h1,
    neg_div,div_self ha]
  norm_num

/-- A fixed point of the coefficient operator satisfies the
literal normalized Feigenbaum equation on the old real
interval. This statement uses the complete infinite series. -/
theorem lanfordWienerReturn_fixed_equation {H : WienerCoeffs}
    (D : LanfordWienerDomain H) (hFix : lanfordWienerReturn H=H)
    {x : ℝ} (hx : |x|≤1) :
    let a := lanfordWienerScale H
    let F := lanfordWienerRealMap H
    F (F (-a*x))= -a*F x := by
  let z := (x^2-1)/(5/2)
  let a := lanfordWienerScale H
  have hsq : x^2≤1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs,one_pow] using hh
  have hz : |z|≤1 := by
    dsimp [z]
    rw [abs_le]
    exact ⟨by linarith only [sq_nonneg x],by linarith only [hsq]⟩
  have ha : a≠0 := by have hh := D.scale_interval.1; change a≥(399:ℝ)/1000 at hh; linarith only [hh]
  have hh := lanfordWienerDivide_eval hz (lanfordWienerNumerator_root D)
  change wienerEval z (lanfordWienerNumerator H)=(1+(5/2)*z)*wienerEval z (lanfordWienerReturn H) at hh
  rw [hFix,lanfordWienerNumerator_eval D hz,show 1+(5/2)*z=x^2 by dsimp [z]; ring] at hh
  have hfx : a^2*x^2=(-a*x)^2 := by ring
  change lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H ((-a*x)^2))^2)=
    -a*(1-x^2*wienerEval z H)
  change 1+lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H (a^2*x^2))^2)/a=
    x^2*wienerEval z H at hh
  field_simp [ha] at hh
  rw [hfx] at hh
  linarith only [hh]

/-- Lanford's preconditioner is diagonal: 1/3.669 in
coordinate zero and -1 in all tail coordinates. -/
def lanfordWienerPreconditioner (H : WienerCoeffs) : WienerCoeffs :=
  -H+wienerConst ((1+(1000:ℝ)/3669)*H 0)

theorem lanfordWienerPreconditioner_eq_zero {H : WienerCoeffs}
    (h : lanfordWienerPreconditioner H=0) : H=0 := by
  have h0 := congrArg (fun f : WienerCoeffs => f 0) h
  change -H 0+wienerConst ((1+(1000:ℝ)/3669)*H 0) 0=0 at h0
  simp [wienerMonomial_apply] at h0
  have h0' : H 0=0 := by linarith only [h0]
  have hh : -H=0 := by
    simpa [lanfordWienerPreconditioner,h0',wienerConst,wienerMonomial] using h
  exact neg_eq_zero.mp hh

def lanfordWienerNewton (H : WienerCoeffs) : WienerCoeffs :=
  H-lanfordWienerPreconditioner (lanfordWienerReturn H-H)

theorem lanfordWienerNewton_fixed_implies_return_fixed {H : WienerCoeffs}
    (h : lanfordWienerNewton H=H) : lanfordWienerReturn H=H := by
  have hh : H-lanfordWienerPreconditioner (lanfordWienerReturn H-H)=H := h
  have hP : lanfordWienerPreconditioner (lanfordWienerReturn H-H)=0 := sub_eq_self.mp hh
  exact sub_eq_zero.mp (lanfordWienerPreconditioner_eq_zero hP)

#print axioms lanfordWienerNumerator_eval
#print axioms lanfordWienerNumerator_root
#print axioms lanfordWienerReturn_fixed_equation
#print axioms lanfordWienerNewton_fixed_implies_return_fixed

end
end FeigenbaumTangency
