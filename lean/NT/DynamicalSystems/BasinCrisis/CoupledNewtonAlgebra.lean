import Mathlib

namespace BasinCrisis

noncomputable section

/-- Data of the retained triangular linearized conjugacy system, in
fast, slow and tangent order. All three shear terms are present. -/
structure CoupledNewtonData (A : Type*) where
  U : A
  T : A
  D : A
  fm : A
  fv : A
  sm : A
  sv : A
  tm : A
  tv : A
  fastRhs : A
  slowRhs : A
  tangentRhs : A
  heightRhs : A

/-- Coordinates of a linear Newton correction before solving for the
logarithmic scale. The final entries are the two physical parameters. -/
abbrev NewtonDirections (A : Type*) := A × A × A × ℂ × ℂ

namespace CoupledNewtonData

variable {A : Type*} [CommRing A] [Algebra ℂ A]

def pivotNormalize (mean : A →ₗ[ℂ] ℂ) (rhs column : A) : A :=
  rhs - (mean rhs / mean column) • column

/-- Taking the mean isolates the scalar coefficient in an affine
cohomology equation. Division makes the remaining datum mean-free. -/
theorem mean_pivot_normalize (mean : A →ₗ[ℂ] ℂ) (rhs column : A)
    (h : mean column ≠ 0) : mean (pivotNormalize mean rhs column) = 0 := by
  rw [pivotNormalize, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

theorem mean_pivot_neg_direction (mean : A →ₗ[ℂ] ℂ) (column shear : A)
    (h : mean column ≠ 0) : mean (- (shear + (-mean shear / mean column) • column)) = 0 := by
  rw [map_neg, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, add_neg_cancel, neg_zero]

/-- The two retained slow columns after fast elimination. -/
def slowColumnM (B : CoupledNewtonData A) (xm : A) : A := B.sm + B.D * xm

def slowColumnV (B : CoupledNewtonData A) (xv : A) : A := B.sv + B.D * xv

def slowData (B : CoupledNewtonData A) (x0 : A) : A := B.slowRhs - B.D * x0

structure NewtonSlowReduction (A : Type*) where
  m0 : ℂ
  mv : ℂ
  fast0 : A
  fastv : A
  slow0 : A
  slowv : A

/-- Eliminate the fast equation and the slow mean, keeping the free
angular parameter. `fast0+v fastv` is the actual fast solution. -/
def reduceSlow (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ) (x0 xm xv : A) : NewtonSlowReduction A :=
  let a := mean (B.slowColumnM xm)
  let k := mean (B.slowData x0) / a
  let v := -mean (B.slowColumnV xv) / a
  ⟨k, v, x0 + k • xm, xv + v • xm,
    B.slowData x0 - k • B.slowColumnM xm,
    -(B.slowColumnV xv + v • B.slowColumnM xm)⟩

theorem reduceSlow_mean (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ) (x0 xm xv : A)
    (h : mean (B.slowColumnM xm) ≠ 0) :
    mean (B.reduceSlow mean x0 xm xv).slow0 = 0 ∧ mean (B.reduceSlow mean x0 xm xv).slowv = 0 :=
  ⟨mean_pivot_normalize mean (B.slowData x0) (B.slowColumnM xm) h,
    mean_pivot_neg_direction mean (B.slowColumnM xm) (B.slowColumnV xv) h⟩

/-- The two equations already solved after one keeps the constant slow
mode free. That free constant has no effect on the fast or slow row. -/
theorem reduceSlow_rows (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ)
    (F C : A →ₗ[ℂ] A) (hc : C 1 = 0)
    (x0 xm xv : A) (h0 : F x0 = B.fastRhs) (hm : F xm = -B.fm) (hv : F xv = -B.fv)
    (y0 yv : A)
    (hy0 : C y0 = (B.reduceSlow mean x0 xm xv).slow0)
    (hyv : C yv = (B.reduceSlow mean x0 xm xv).slowv)
    (v q : ℂ) :
    let S := B.reduceSlow mean x0 xm xv
    let m := S.m0 + v * S.mv
    let x := S.fast0 + v • S.fastv
    let y := y0 + v • yv + q • (1 : A)
    F x + m • B.fm + v • B.fv = B.fastRhs ∧
      C y + B.D * x + m • B.sm + v • B.sv = B.slowRhs := by
  change _ ∧ _
  constructor
  · simp only [reduceSlow, map_add, map_smul, h0, hm, hv]
    module
  · simp only [map_add, map_smul, hc, smul_zero, hy0, hyv, reduceSlow,
      slowColumnM, slowColumnV, slowData, mul_add, mul_smul_comm]
    module

structure NewtonTangentReduction (A : Type*) where
  v0 : ℂ
  vq : ℂ
  tangent0 : A
  tangentq : A

def tangentColumn (B : CoupledNewtonData A) (S : NewtonSlowReduction A) (yv : A) : A :=
  B.U * S.fastv + B.T * yv + S.mv • B.tm + B.tv

def tangentData (B : CoupledNewtonData A) (S : NewtonSlowReduction A) (y0 : A) : A :=
  B.tangentRhs - B.U * S.fast0 - B.T * y0 - S.m0 • B.tm

/-- Eliminate the tangent mean, retaining the height-to-phase shear
even if it persists at the final neutral circle. -/
def reduceTangent (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ) (S : NewtonSlowReduction A)
    (y0 yv : A) : NewtonTangentReduction A :=
  let a := mean (B.tangentColumn S yv)
  let k := mean (B.tangentData S y0) / a
  let q := -mean B.T / a
  ⟨k, q, B.tangentData S y0 - k • B.tangentColumn S yv, -(B.T + q • B.tangentColumn S yv)⟩

theorem reduceTangent_mean (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ)
    (S : NewtonSlowReduction A) (y0 yv : A)
    (h : mean (B.tangentColumn S yv) ≠ 0) :
    mean (B.reduceTangent mean S y0 yv).tangent0 = 0 ∧
      mean (B.reduceTangent mean S y0 yv).tangentq = 0 :=
  ⟨mean_pivot_normalize mean (B.tangentData S y0) (B.tangentColumn S yv) h,
    mean_pivot_neg_direction mean (B.tangentColumn S yv) B.T h⟩

def direction0 (S : NewtonSlowReduction A) (W : NewtonTangentReduction A)
    (y0 yv t0 : A) : NewtonDirections A :=
  ⟨S.fast0 + W.v0 • S.fastv, y0 + W.v0 • yv, t0, S.m0 + W.v0 * S.mv, W.v0⟩

def directionq (S : NewtonSlowReduction A) (W : NewtonTangentReduction A)
    (yv tq : A) : NewtonDirections A :=
  ⟨W.vq • S.fastv, W.vq • yv + 1, tq, W.vq * S.mv, W.vq⟩

def heightData (B : CoupledNewtonData A) (J : NewtonDirections A →ₗ[ℂ] A) (p0 : NewtonDirections A) : A :=
  B.heightRhs - J p0

def heightDatumReduced (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ)
    (J : NewtonDirections A →ₗ[ℂ] A) (p0 pq : NewtonDirections A) : A :=
  pivotNormalize mean (B.heightData J p0) (J pq)

/-- The last scalar division is the mean of the actual logarithmic
normal-multiplier response, including the corrections to all rows. -/
theorem heightDatumReduced_mean (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ)
    (J : NewtonDirections A →ₗ[ℂ] A) (p0 pq : NewtonDirections A) (h : mean (J pq) ≠ 0) :
    mean (B.heightDatumReduced mean J p0 pq) = 0 :=
  mean_pivot_normalize mean (B.heightData J p0) (J pq) h

def NewtonRows (B : CoupledNewtonData A) (F C : A →ₗ[ℂ] A)
    (J : NewtonDirections A →ₗ[ℂ] A) (p : NewtonDirections A) (η : A) : Prop :=
  let (x, y, t, m, v) := p
  F x + m • B.fm + v • B.fv = B.fastRhs ∧
  C y + B.D * x + m • B.sm + v • B.sv = B.slowRhs ∧
  C t + B.U * x + B.T * y + m • B.tm + v • B.tv = B.tangentRhs ∧
  C η + J p = B.heightRhs

/-- The sequential reductions solve all four rows of the archived
linear system whenever the supplied fast and mean-free solves satisfy
their equations. This algebra permits using different strip widths for
the intermediate inverse problems before restricting to a common one. -/
theorem coupled_newton_rows (B : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ)
    (F C : A →ₗ[ℂ] A) (hc : C 1 = 0) (J : NewtonDirections A →ₗ[ℂ] A)
    (x0 xm xv : A) (hx0 : F x0 = B.fastRhs) (hxm : F xm = -B.fm) (hxv : F xv = -B.fv)
    (y0 yv : A)
    (hy0 : C y0 = (B.reduceSlow mean x0 xm xv).slow0)
    (hyv : C yv = (B.reduceSlow mean x0 xm xv).slowv)
    (t0 tq : A)
    (ht0 : C t0 = (B.reduceTangent mean (B.reduceSlow mean x0 xm xv) y0 yv).tangent0)
    (htq : C tq = (B.reduceTangent mean (B.reduceSlow mean x0 xm xv) y0 yv).tangentq)
    (η : A)
    (hη : let S := B.reduceSlow mean x0 xm xv
          let W := B.reduceTangent mean S y0 yv
          C η = B.heightDatumReduced mean J (direction0 S W y0 yv t0) (directionq S W yv tq)) :
    let S := B.reduceSlow mean x0 xm xv
    let W := B.reduceTangent mean S y0 yv
    let p0 := direction0 S W y0 yv t0
    let pq := directionq S W yv tq
    let q := mean (B.heightData J p0) / mean (J pq)
    B.NewtonRows F C J (p0 + q • pq) η := by
  let S := B.reduceSlow mean x0 xm xv
  let W := B.reduceTangent mean S y0 yv
  let p0 := direction0 S W y0 yv t0
  let pq := directionq S W yv tq
  let q := mean (B.heightData J p0) / mean (J pq)
  let v := W.v0 + q * W.vq
  let p : NewtonDirections A :=
    ⟨S.fast0 + v • S.fastv, y0 + v • yv + q • (1 : A), t0 + q • tq, S.m0 + v * S.mv, v⟩
  have hp : p0 + q • pq = p := by
    simp only [p0, pq, p, direction0, directionq, v, Prod.add_def, Prod.smul_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · module
    · module
    · simp only [smul_eq_mul]
      ring
  change B.NewtonRows F C J (p0 + q • pq) η
  rw [hp]
  obtain ⟨hF, hC⟩ := B.reduceSlow_rows mean F C hc x0 xm xv hx0 hxm hxv y0 yv hy0 hyv v q
  refine ⟨hF, hC, ?_, ?_⟩
  · change C (t0 + q • tq) + B.U * (S.fast0 + v • S.fastv) +
      B.T * (y0 + v • yv + q • (1 : A)) + (S.m0 + v * S.mv) • B.tm + v • B.tv = B.tangentRhs
    simp only [map_add, map_smul, ht0, htq, v, W, reduceTangent,
      tangentData, tangentColumn, mul_add, mul_smul_comm, mul_one]
    module
  · change C η + J p = B.heightRhs
    rw [← hp, map_add, map_smul]
    change C η = B.heightRhs - J p0 - q • J pq at hη
    rw [hη]
    abel

/-- Reference values for the three scalar pivots give explicit positive
lower bounds allowing the three divisions in the physical regime. -/
theorem coupled_newton_pivot_lower_bounds {ε : ℝ} (hε : 0 < ε) {a b c : ℂ}
    (ha : ‖a - (-(ε : ℂ))‖ ≤ ε/2) (hb : ‖b - 1‖ ≤ 1/2)
    (hc : ‖c - (-(2 * ε : ℝ) : ℂ)‖ ≤ ε) :
    ε/2 ≤ ‖a‖ ∧ (1/2 : ℝ) ≤ ‖b‖ ∧ ε ≤ ‖c‖ := by
  have h1 := norm_sub_norm_le (-(ε : ℂ)) a
  rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) b
  rw [norm_sub_rev, norm_one] at h2
  have h3 := norm_sub_norm_le (-(2 * ε : ℝ) : ℂ) c
  rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε)] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms reduceSlow_mean
#print axioms reduceSlow_rows
#print axioms reduceTangent_mean
#print axioms heightDatumReduced_mean
#print axioms coupled_newton_rows
#print axioms coupled_newton_pivot_lower_bounds

end CoupledNewtonData
end
end BasinCrisis
