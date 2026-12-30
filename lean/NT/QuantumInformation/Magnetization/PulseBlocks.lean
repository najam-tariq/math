import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Matrix
namespace MagnetizationPulse
noncomputable section

def bitSign (b : Bool) : ℝ := if b then 1 else -1

def X : Matrix Bool Bool ℂ := fun i j => if i=j then 0 else 1
def Y : Matrix Bool Bool ℂ := fun i j => if i=j then 0 else if i then Complex.I else -Complex.I
def Z : Matrix Bool Bool ℂ := fun i j => if i=j then if i then -1 else 1 else 0

/-- The exact density update by exp(−s i π X/4) for s=±1. The
normalizing factor appears once on each side of the original matrix. -/
def pulseConjugate (s : Bool) (M : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  ((2:ℂ)⁻¹) • ((1-((bitSign s:ℂ)*Complex.I) • X)*M*(1+((bitSign s:ℂ)*Complex.I) • X))

def hubDensity (r a c : ℝ) : Matrix Bool Bool ℂ :=
  ((2:ℂ)⁻¹) • (1-((r*a:ℝ):ℂ) • X-((r*c:ℝ):ℂ) • Z)

/-- The conditional pulse keeps the X component and changes Z into
the signed Y component. This is the exact unnormalized Bloch difference. -/
theorem pulse_difference (s : Bool) (r a c : ℝ) :
    pulseConjugate s (hubDensity r a c)-hubDensity r a c =
      ((r*c/2:ℝ):ℂ) • (Z+(bitSign s:ℂ) • Y) := by
  ext i j
  cases s <;> cases i <;> cases j <;>
    simp [pulseConjugate,hubDensity,bitSign,X,Y,Z,Matrix.mul_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Sector axes in coordinates (x,z), with a=+ and a=− indexed by Bool. -/
def axisX (a b : Bool) : ℝ := if a then bitSign b*Real.sqrt 3/2 else 0
def axisZ (a : Bool) : ℝ := if a then 1/2 else -1
def sectorWeight (a : Bool) : ℝ := if a then 8/9 else 1/9

theorem unit_axis (a b : Bool) : axisX a b^2+axisZ a^2=1 := by
  have h : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  cases a <;> cases b <;> simp [axisX,axisZ,bitSign,div_pow,h] <;> norm_num

theorem sector_moments :
    (∑ a : Bool,sectorWeight a*axisZ a)=1/3 ∧
      (∑ a : Bool,sectorWeight a*(axisZ a)^3)=0 := by
  simp only [Fintype.sum_bool]
  norm_num [sectorWeight,axisZ]

/-- In the fixed dominant sectors, the stationary contribution has
zero mean in both coordinates. -/
theorem stationary_axis_cancel :
    (∑ a : Bool,∑ b : Bool,sectorWeight a/2*(axisZ a)^2*axisX a b)=0 ∧
      (∑ a : Bool,∑ _b : Bool,sectorWeight a/2*(axisZ a)^2*axisZ a)=0 := by
  simp only [Fintype.sum_bool]
  norm_num [axisX,axisZ,bitSign,sectorWeight]
  ring

/-- Sector average of the exact two pulse updates at a common
effective polarization. The source's bath averaging supplies the
particular effective polarization; this identity is algebraic. -/
def weightedPulseChange (s : Bool) (r : ℝ) : Matrix Bool Bool ℂ :=
  ∑ a : Bool,∑ b : Bool,((sectorWeight a/2:ℝ):ℂ) •
    (pulseConjugate s (hubDensity r (axisX a b) (axisZ a))-
      hubDensity r (axisX a b) (axisZ a))

theorem weighted_pulse_change (s : Bool) (r : ℝ) :
    weightedPulseChange s r=((r/6:ℝ):ℂ) • (Z+(bitSign s:ℂ) • Y) := by
  unfold weightedPulseChange
  simp_rw [pulse_difference,smul_smul]
  simp only [Fintype.sum_bool,← add_smul]
  congr 1
  norm_num [sectorWeight,axisZ]
  ring

theorem weighted_pulse_gap (r : ℝ) :
    weightedPulseChange true r-weightedPulseChange false r=((r/3:ℝ):ℂ) • Y := by
  rw [weighted_pulse_change,weighted_pulse_change]
  ext i j
  cases i <;> cases j <;> simp [bitSign,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Y,Z] <;> ring

theorem mixed_pair_modulus_sq (x t : ℝ) :
    Complex.normSq (Complex.cosh ((x:ℂ)+(t:ℂ)*Complex.I))=
      Real.cosh x^2-Real.sin t^2 := by
  rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ← Complex.ofReal_cosh,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_sin]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    sub_zero,zero_add,add_zero]
  have ht := Real.sin_sq_add_cos_sq t
  have hx := Real.cosh_sq_sub_sinh_sq x
  linear_combination (Real.cosh x)^2 * ht - (Real.sin t)^2 * hx

#print axioms pulse_difference
#print axioms stationary_axis_cancel
#print axioms weighted_pulse_gap
#print axioms mixed_pair_modulus_sq
end
end MagnetizationPulse
