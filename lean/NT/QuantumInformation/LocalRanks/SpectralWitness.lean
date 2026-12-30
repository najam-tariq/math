import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {K : Type*} [Fintype K] [DecidableEq K]

def mean (a : K→ℝ) : ℝ := (∑ k,a k)/(Fintype.card K:ℝ)

def sgn (x : ℝ) : ℝ := if 0<x then 1 else if x<0 then -1 else 0

lemma abs_sgn_le (x : ℝ) : |sgn x|≤1 := by
  by_cases hp : 0<x
  · simp [sgn,hp]
  · by_cases hn : x<0 <;> simp [sgn,hp,hn]

lemma sgn_mul_eq_abs (x : ℝ) : sgn x*x=|x| := by
  unfold sgn
  split
  · simp [abs_of_pos ‹0<x›]
  · split
    · simp [abs_of_neg ‹x<0›]
    · have h : x=0 := le_antisymm (le_of_not_gt ‹¬0<x›) (le_of_not_gt ‹¬x<0›)
      simp [h]

lemma sum_const_mean (a : K→ℝ) : (∑ _k : K,mean a)=∑ k,a k := by
  cases isEmpty_or_nonempty K with
  | inl h => letI := h; simp
  | inr h =>
    letI := h
    have he : (Fintype.card K:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mean]
    field_simp

def centeredSign (a : K→ℝ) (k : K) : ℝ :=
  sgn (a k-mean a)-mean (fun j => sgn (a j-mean a))

def diagonalWitness (a : K→ℝ) : Matrix K K ℂ :=
  Matrix.diagonal (fun k => (centeredSign a k:ℂ))

lemma centeredSign_sum (a : K→ℝ) : (∑ k,centeredSign a k)=0 := by
  unfold centeredSign
  rw [Finset.sum_sub_distrib,sum_const_mean,sub_self]

lemma centeredSign_pairing (a : K→ℝ) :
    (∑ k,a k*centeredSign a k)=∑ k,|a k-mean a| := by
  let s := fun k => sgn (a k-mean a)
  have h₁ : (∑ k,a k*mean s)=(∑ k,mean a*s k) := by
    rw [← Finset.sum_mul,← Finset.mul_sum,← sum_const_mean a,← sum_const_mean s]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  change (∑ k,a k*(s k-mean s))=∑ k,|a k-mean a|
  simp_rw [mul_sub,Finset.sum_sub_distrib,h₁,← Finset.sum_sub_distrib,← sub_mul,mul_comm _ (s _)]
  simp only [s,sgn_mul_eq_abs]

lemma centeredSign_abs_le (a : K→ℝ) (k : K) : |centeredSign a k|≤2 := by
  have hcard : 0<(Fintype.card K:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k⟩)
  let s := fun j => sgn (a j-mean a)
  have hav : |mean s|≤1 := by
    unfold mean
    rw [abs_div,abs_of_pos hcard]
    apply (div_le_iff₀ hcard).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ i,|s i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : K,(1:ℝ) := Finset.sum_le_sum fun i _ => abs_sgn_le _
      _ = _ := by simp
  exact (abs_sub _ _).trans (by linarith only [abs_sgn_le (a k-mean a),hav])

theorem diagonalWitness_trace_zero (a : K→ℝ) : (diagonalWitness a).trace=0 := by
  rw [diagonalWitness,Matrix.trace_diagonal,← Complex.ofReal_sum,centeredSign_sum,Complex.ofReal_zero]

theorem diagonalWitness_opNorm_le (a : K→ℝ) : ‖diagonalWitness a‖≤2 := by
  rw [diagonalWitness,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : 0≤(2:ℝ))]
  intro k
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact centeredSign_abs_le a k

theorem diagonalWitness_pairing (a : K→ℝ) :
    (Matrix.diagonal (fun k => (a k:ℂ))*diagonalWitness a).trace =
      ((∑ k,|a k-mean a|):ℝ) := by
  rw [diagonalWitness,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum,centeredSign_pairing]

variable {X : Type*} [Fintype X] [DecidableEq X]

def tailObservable (B : Matrix X K ℂ) (a : K→ℝ) : Matrix X X ℂ :=
  B*diagonalWitness a*Bᴴ

def tailSpectrum (B : Matrix X K ℂ) (a : K→ℝ) : Matrix X X ℂ :=
  B*Matrix.diagonal (fun k => (a k:ℂ))*Bᴴ

/-- A centered sign observable sees exactly the L¹ tail deviation.
The fixed outlier term has zero pairing whenever it annihilates the
isometric tail subspace. -/
theorem tailObservable_pairing (B : Matrix X K ℂ) (hB : Bᴴ*B=1)
    (Q : Matrix X X ℂ) (hQ : Q*B=0) (a : K→ℝ) :
    ((Q+tailSpectrum B a)*tailObservable B a).trace=(∑ k,|a k-mean a|:ℝ) := by
  unfold tailSpectrum tailObservable
  rw [Matrix.add_mul,← Matrix.mul_assoc Q (B*diagonalWitness a) Bᴴ,
    ← Matrix.mul_assoc Q B (diagonalWitness a),hQ,Matrix.zero_mul,Matrix.zero_mul,zero_add]
  calc
    _ = (B*(Matrix.diagonal (fun k => (a k:ℂ))*diagonalWitness a)*Bᴴ).trace := by
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bᴴ B (diagonalWitness a*Bᴴ),hB,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.trace_mul_cycle,hB,Matrix.one_mul,diagonalWitness_pairing]

section Product
variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

def squaredSize {Y : Type*} [Fintype Y] (v : Y→ℂ) : ℝ := ∑ y,‖v y‖^2

def tensorVector (a : A→ℂ) (b : D→ℂ) : A×D→ℂ := fun i => a i.1*b i.2

def productPureDensities : Set (Matrix (A×D) (A×D) ℂ) :=
  {M | ∃ (a : A→ℂ) (b : D→ℂ),squaredSize a=1 ∧ squaredSize b=1 ∧
    M=vecMulVec (tensorVector a b) (star (tensorVector a b))}

def separableDensities : Set (Matrix (A×D) (A×D) ℂ) :=
  convexHull ℝ productPureDensities

def pairing (W M : Matrix (A×D) (A×D) ℂ) : ℝ := (M*W).trace.re

lemma pairing_linear (W : Matrix (A×D) (A×D) ℂ) :
    IsLinearMap ℝ (pairing W) := by
  constructor
  · intro x y
    simp only [pairing,Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  · intro c x
    simp only [pairing,Matrix.smul_mul,Matrix.trace_smul]
    exact RCLike.smul_re (K:=ℂ) c ((x*W).trace)

/-- The linear witness cannot exceed the product-state support bound
on any separable state in the original definition. -/
theorem pairing_le_on_separable (W : Matrix (A×D) (A×D) ℂ) (s : ℝ)
    (h : ∀ M∈productPureDensities,pairing W M≤s) {ρ : Matrix (A×D) (A×D) ℂ}
    (hρ : ρ∈separableDensities) : pairing W ρ≤s :=
  convexHull_min (t:={x | pairing W x≤s}) h (convex_halfSpace_le (pairing_linear W) s) hρ

theorem nonflat_tail_entangled_of_support
    (B : Matrix (A×D) K ℂ) (hB : Bᴴ*B=1)
    (Q : Matrix (A×D) (A×D) ℂ) (hQ : Q*B=0) (a : K→ℝ)
    (s : ℝ) (hs : s<∑ k,|a k-mean a|)
    (h : ∀ M∈productPureDensities,pairing (tailObservable B a) M≤s) :
    Q+tailSpectrum B a ∉ separableDensities := by
  intro hρ
  have h' := pairing_le_on_separable _ s h hρ
  unfold pairing at h'
  rw [tailObservable_pairing B hB Q hQ a,Complex.ofReal_re] at h'
  exact (not_lt_of_ge h') hs

end Product

#print axioms diagonalWitness_trace_zero
#print axioms diagonalWitness_opNorm_le
#print axioms tailObservable_pairing
#print axioms nonflat_tail_entangled_of_support
end
end SeparableVolume
