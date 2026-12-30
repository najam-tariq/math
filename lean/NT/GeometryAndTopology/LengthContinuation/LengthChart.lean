import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace FGLength

open Matrix Set Complex
open scoped ComplexOrder Matrix.Norms.Elementwise Topology

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

noncomputable section

def traceSq (A : M2) : ℂ := (trace A)^ (2:ℕ) / det A

def rightHalf : Set ℂ := {w | 4 < w.re}

def rootSum (w : ℂ) : ℂ := (Complex.sqrt w + Complex.sqrt (w-4))/2

def lengthOnHalfPlane (w : ℂ) : ℂ := 2 * Complex.log (rootSum w)

def matrixChart : Set M2 := {A | det A ≠ 0 ∧ traceSq A ∈ rightHalf}

def matrixLength (A : M2) : ℂ := lengthOnHalfPlane (traceSq A)

theorem sqrt_re_pos {w : ℂ} (h : 0<w.re) : 0<(Complex.sqrt w).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_pos.2 (by positivity)

theorem rootSum_re_pos {w : ℂ} (h : w ∈ rightHalf) : 0<(rootSum w).re := by
  change 4 < w.re at h
  have h₀ : 0<w.re := by linarith
  have h₁ : 0<(w-4).re := by norm_num; linarith
  have h₂ := sqrt_re_pos h₀
  have h₃ := sqrt_re_pos h₁
  unfold rootSum
  rw [div_eq_mul_inv, mul_comm]
  norm_num [Complex.mul_re,Complex.add_re]
  linarith

theorem open_rightHalf : IsOpen rightHalf :=
  isOpen_Ioi.preimage Complex.continuous_re

theorem holomorphic_scalar : DifferentiableOn ℂ lengthOnHalfPlane rightHalf := by
  intro w h
  change 4 < w.re at h
  have h₀ : w ∈ slitPlane := Or.inl (by linarith)
  have h₁ : w-4 ∈ slitPlane := Or.inl (by norm_num; linarith)
  have hd₀ : DifferentiableAt ℂ Complex.sqrt w := Complex.differentiableAt_sqrt h₀
  have hd₁ : DifferentiableAt ℂ (fun z : ℂ=>Complex.sqrt (z-4)) w :=
    (Complex.differentiableAt_sqrt h₁).comp w (differentiableAt_id.sub_const _)
  have hh : DifferentiableAt ℂ rootSum w := (hd₀.add hd₁).div_const _
  have hlo : rootSum w ∈ slitPlane := Or.inl (rootSum_re_pos h)
  exact ((Complex.differentiableAt_log hlo).comp w hh |>.const_mul _).differentiableWithinAt

theorem holomorphic_traceSq {A : M2} (h : det A ≠ 0) :
    DifferentiableAt ℂ traceSq A := by
  have hn : DifferentiableAt ℂ (fun x : M2 => trace x ^ (2:ℕ)) A := by
    simp only [Matrix.trace_fin_two]
    fun_prop
  have hd : DifferentiableAt ℂ (fun x : M2 => det x) A := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) (det A) := differentiableAt_inv h
  simpa only [div_eq_mul_inv] using hn.mul (hi.comp A hd)

theorem isOpen_matrixChart : IsOpen matrixChart := by
  rw [isOpen_iff_mem_nhds]
  intro A hA
  have hh : Continuous (fun B : M2 => det B) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have h₀ : {B : M2 | det B ≠ 0} ∈ 𝓝 A :=
    (isOpen_ne.preimage hh).mem_nhds hA.1
  have h₁ : traceSq ⁻¹' rightHalf ∈ 𝓝 A :=
    (holomorphic_traceSq hA.1).continuousAt.preimage_mem_nhds (open_rightHalf.mem_nhds hA.2)
  exact Filter.inter_mem h₀ h₁

theorem holomorphic_matrix : DifferentiableOn ℂ matrixLength matrixChart := by
  intro A hA
  exact (holomorphic_scalar (traceSq A) hA.2).comp A
    (holomorphic_traceSq hA.1).differentiableWithinAt (fun _ hz=>hz.2)

theorem traceSq_scale (A : M2) {c : ℂ} (hc : c ≠ 0) :
    traceSq (c • A)=traceSq A := by
  simp only [traceSq,trace_smul,smul_eq_mul,det_smul,Fintype.card_fin,mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem traceSq_conj (A P Q : M2) (h : Q*P=1) :
    traceSq (P*A*Q)=traceSq A := by
  have h₀ : trace (P*A*Q)=trace A := by
    rw [Matrix.trace_mul_comm (P*A) Q,←mul_assoc,h,one_mul]
  have h₁ : det (P*A*Q)=det A := by
    have hd : det Q * det P = 1 := by rw [←det_mul,h,det_one]
    rw [det_mul,det_mul, mul_comm _ (det Q),←mul_assoc,hd, one_mul]
  simp [traceSq,h₀,h₁]

theorem expanding_eigenvalue {a : ℝ} (ha : 1<a) :
    ((a+a⁻¹)^ (2:ℕ) : ℝ)>4 ∧ rootSum (((a+a⁻¹)^ (2:ℕ) : ℝ) : ℂ)=(a:ℂ) := by
  have a₀ : 0<a := by linarith
  have hi₀ : 0<a⁻¹ := inv_pos.mpr a₀
  have hi₁ : a⁻¹<1 := (inv_lt_one₀ a₀).2 ha
  have hd₀ : 0<a-a⁻¹ := by linarith
  have hsum : (0:ℝ)≤a+a⁻¹ := by positivity
  have hsq : (a+a⁻¹)^ (2:ℕ)-4=(a-a⁻¹)^ (2:ℕ) := by
    field_simp [a₀.ne']
    ring
  refine ⟨?_,?_⟩
  · nlinarith [sq_pos_of_pos hd₀]
  · have hsqrt (x : ℝ) (hx : 0≤x) :
        Complex.sqrt (((x^ (2:ℕ) : ℝ)) : ℂ) = (x:ℂ) := by
      have hnon : (0:ℂ) ≤ ((x^ (2:ℕ) : ℝ):ℂ) :=
        RCLike.ofReal_nonneg.mpr (sq_nonneg x)
      exact (Complex.sqrt_of_nonneg hnon).trans (by rw [Complex.ofReal_re,Real.sqrt_sq hx])
    have h₀ := hsqrt (a+a⁻¹) hsum
    have h₁ : Complex.sqrt ((((a+a⁻¹)^ (2:ℕ) : ℝ) : ℂ)-4)=((a-a⁻¹:ℝ):ℂ) := by
      rw [←show (((a+a⁻¹)^ (2:ℕ)-4 : ℝ):ℂ)=((((a+a⁻¹)^ (2:ℕ):ℝ):ℂ)-4) by push_cast; rfl,hsq]
      exact hsqrt _ hd₀.le
    unfold rootSum
    rw [h₀,h₁]
    push_cast
    ring

theorem positive_real_length {a : ℝ} (ha : 1<a) :
    lengthOnHalfPlane (((a+a⁻¹)^ (2:ℕ) : ℝ) : ℂ)=((2*Real.log a:ℝ):ℂ) := by
  have a₀ : 0≤a := by linarith
  unfold lengthOnHalfPlane
  rw [(expanding_eigenvalue ha).2,← Complex.ofReal_log a₀]
  push_cast
  rfl

#print axioms holomorphic_matrix
#print axioms positive_real_length

end
end FGLength
