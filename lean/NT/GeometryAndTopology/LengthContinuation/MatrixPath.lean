import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups

abbrev SLC := SL(2, ℂ)

noncomputable section

def diag (t : ℂ) (ht : t ≠ 0) : SLC :=
  ⟨!![t,0;0,t⁻¹], by simp [Matrix.det_fin_two_of, ht]⟩

def initialB (p q r s : ℂ) (h : p*s-q*r=1) : SLC :=
  ⟨!![p,q;r,s], by simpa [Matrix.det_fin_two_of] using h⟩

def comm (A B : SLC) : SLC := A*B*A⁻¹*B⁻¹

def rawTwist (p q r s t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p*t,q*t⁻¹;r*t,s*t⁻¹]

def twist (B : SLC) (t : ℂ) (ht : t ≠ 0) : SLC :=
  B * diag t ht

theorem twist_entries (p q r s t : ℂ) (ht : t ≠ 0) (h : p*s-q*r=1) :
    ((twist (initialB p q r s h) t ht : SLC) : Matrix (Fin 2) (Fin 2) ℂ) =
      rawTwist p q r s t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [twist,initialB,diag,rawTwist,Matrix.mul_apply,Fin.sum_univ_two]

theorem diagonal_commute (a t : ℂ) (ha : a ≠ 0) (ht : t ≠ 0) :
    Commute (diag a ha) (diag t ht) := by
  show diag a ha * diag t ht = diag t ht * diag a ha
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem comm_twist (a t : ℂ) (ha : a ≠ 0) (ht : t ≠ 0) (B : SLC) :
    comm (diag a ha) (twist B t ht)=comm (diag a ha) B := by
  let A := diag a ha
  let D := diag t ht
  have hd : D * A⁻¹ = A⁻¹ * D := (diagonal_commute a t ha ht).symm.inv_right.eq
  change A * (B * D) * A⁻¹ * (B * D)⁻¹ = A * B * A⁻¹ * B⁻¹
  have hcancel : D*(A⁻¹*(D⁻¹*B⁻¹))=A⁻¹*B⁻¹ := by
    calc
      _ = (D*A⁻¹)*(D⁻¹*B⁻¹) := (mul_assoc ..).symm
      _ = _ := by rw [hd,mul_assoc,←mul_assoc D D⁻¹ B⁻¹,mul_inv_cancel,one_mul]
  simp only [_root_.mul_inv_rev,mul_assoc]
  rw [hcancel]

theorem trace_twist (p q r s t : ℂ) (ht : t ≠ 0) (h : p*s-q*r=1) :
    trace (twist (initialB p q r s h) t ht).val = p*t+s*t⁻¹ := by
  rw [twist_entries,rawTwist,Matrix.trace_fin_two_of]

def minusIdentity : SLC := ⟨-1, by simp [det_neg]⟩

theorem trace_zero_square (B : SLC) (h : trace B.val = 0) :
    B^2=minusIdentity := by
  have hd : B.val.det=1 := B.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at h
  have hs : B.val 1 1 = -(B.val 0 0) := eq_neg_of_add_eq_zero_right h
  rw [hs] at hd
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,minusIdentity,Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply,hs] <;>
    try ring
  all_goals linear_combination -hd

def tEnd (p s : ℝ) : ℂ := Complex.I * ((Real.sqrt (s/p) : ℝ) : ℂ)

theorem tEnd_im_pos {p s : ℝ} (hp : 0<p) (hs : 0<s) : 0<(tEnd p s).im := by
  simpa [tEnd,Complex.mul_im] using Real.sqrt_pos.2 (div_pos hs hp)

theorem tEnd_ne {p s : ℝ} (hp : 0<p) (hs : 0<s) : tEnd p s ≠ 0 := by
  intro h
  have hh := tEnd_im_pos hp hs
  simp [h] at hh

theorem end_trace_zero {p s : ℝ} (hp : 0<p) (hs : 0<s) :
    (p:ℂ)*tEnd p s + (s:ℂ)*(tEnd p s)⁻¹=0 := by
  have ht := tEnd_ne hp hs
  have hsq : (tEnd p s)^2=-(s:ℂ)/(p:ℂ) := by
    unfold tEnd
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt (div_nonneg hs.le hp.le)]
    push_cast
    ring
  apply (mul_right_cancel₀ ht)
  rw [zero_mul,add_mul, mul_assoc,←pow_two,hsq,mul_assoc,inv_mul_cancel₀ ht,mul_one]
  have hpc : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

/-- A straight segment stays in the punctured parameter plane. The
positive imaginary part of the endpoint is used only at the last point. -/
def pathT (p s u : ℝ) : ℂ := ((1-u:ℝ):ℂ)+(u:ℂ)*tEnd p s

theorem continuous_pathT (p s : ℝ) : Continuous (pathT p s) := by
  unfold pathT
  fun_prop

@[simp] theorem pathT_zero (p s : ℝ) : pathT p s 0=1 := by simp [pathT]
@[simp] theorem pathT_one (p s : ℝ) : pathT p s 1=tEnd p s := by simp [pathT]

theorem pathT_ne {p s u : ℝ} (hp : 0<p) (hs : 0<s) (hu : u∈Icc (0:ℝ) 1) :
    pathT p s u ≠ 0 := by
  by_cases h : u=1
  · subst u; simpa using tEnd_ne hp hs
  have hl : u<1 := lt_of_le_of_ne hu.2 h
  have hre : (pathT p s u).re=1-u := by
    simp [pathT,tEnd,Complex.mul_re]
  intro hz
  rw [hz,Complex.zero_re] at hre
  linarith

theorem continuous_rawTwistOn (p q r s : ℂ) :
    ContinuousOn (rawTwist p q r s) {t | t ≠ 0} := by
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  have hId : ContinuousOn (fun t : ℂ => t) {t | t ≠ 0} := continuous_id.continuousOn
  have hInv : ContinuousOn (fun t : ℂ => t⁻¹) {t | t ≠ 0} :=
    hId.inv₀ (fun _ ht => ht)
  fin_cases i <;> fin_cases j <;> simp [rawTwist] <;>
    exact continuousOn_const.mul (by first | exact hId | exact hInv)

end
end FGLength
