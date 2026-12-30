import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Finset Matrix
open scoped BigOperators ComplexConjugate Classical
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

abbrev Site := ZMod d
abbrev Hubs := Site d × Site d

/-- First coordinate is the Weyl phase label, second is the shift. -/
abbrev BellLabel := Site d × Site d

def phase (z : Site d) : ℂ := ZMod.stdAddChar z

lemma phase_zero : phase d 0=1 := AddChar.map_zero_eq_one _

lemma phase_add (x y : Site d) : phase d (x+y)=phase d x*phase d y :=
  AddChar.map_add_eq_mul _ _ _

lemma phase_star (x : Site d) : star (phase d x)=phase d (-x) := by
  change (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x)
  have h : 0<ringChar (ZMod d) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne d)
  rw [AddChar.starComp_apply h,AddChar.inv_apply]

lemma phase_sum (b : Site d) :
    (∑ a : Site d, phase d (a*b))=if b=0 then (d:ℂ) else 0 := by
  simpa only [phase,ZMod.card,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar d)

lemma phase_star_mul (x y : Site d) :
    star (phase d x)*phase d y=phase d (y-x) := by
  rw [phase_star,← phase_add]
  congr 1
  abel

lemma phase_unit (x : Site d) : star (phase d x)*phase d x=1 := by
  rw [phase_star_mul,sub_self,phase_zero]

/-- Use unnormalized Bell coefficients to avoid a square root in
finite summations. The normalization is included in the projector. -/
def bellCoeff (u : BellLabel d) (x : Hubs d) : ℂ :=
  if x.2=x.1+u.2 then phase d (x.1*u.1) else 0

lemma bell_overlap_row (u v : BellLabel d) (a : Site d) :
    (∑ c : Site d, star (bellCoeff d u (a,c))*bellCoeff d v (a,c)) =
      if u.2=v.2 then phase d (a*(v.1-u.1)) else 0 := by
  by_cases h : u.2=v.2
  · have he (c : Site d) :
        star (bellCoeff d u (a,c))*bellCoeff d v (a,c)=
          if c=a+u.2 then phase d (a*(v.1-u.1)) else 0 := by
      by_cases hc : c=a+u.2
      · have hc' : c=a+v.2 := by simpa only [h] using hc
        have h1 : bellCoeff d u (a,c)=phase d (a*u.1) := if_pos hc
        have h2 : bellCoeff d v (a,c)=phase d (a*v.1) := if_pos hc'
        rw [h1,h2,if_pos hc,phase_star_mul,mul_sub]
      · have hc' : c≠a+v.2 := by simpa only [← h] using hc
        simp [bellCoeff,hc,hc']
    rw [if_pos h]
    simp_rw [he]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c=a+u.2
    · have hc' : c≠a+v.2 := fun hh => h (add_left_cancel (hc.symm.trans hh))
      simp [bellCoeff,hc']
    · simp [bellCoeff,hc]

/-- The generalized Bell vectors have squared norm d and are pairwise
orthogonal, for arbitrary positive integer local dimension. -/
theorem bell_overlap (u v : BellLabel d) :
    (∑ x : Hubs d, star (bellCoeff d u x)*bellCoeff d v x) =
      if u=v then (d:ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [bell_overlap_row]
  by_cases h : u.2=v.2
  · simp only [h,if_true]
    rw [phase_sum]
    have hEq : v.1-u.1=0 ↔ u=v := by
      rw [sub_eq_zero,Prod.ext_iff]
      simp only [h,and_true,eq_comm]
    by_cases hu : u=v
    · simp [hu]
    · have hn : v.1-u.1≠0 := fun hs => hu (hEq.mp hs)
      rw [if_neg hn,if_neg hu]
  · have hu : u≠v := fun he => h (congrArg Prod.snd he)
    simp [h,hu]

def bellMatrix : Matrix (Hubs d) (BellLabel d) ℂ := fun x u => bellCoeff d u x

lemma dimension_ne_zero : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)

lemma bellMatrix_column_gram :
    (bellMatrix d)ᴴ*(bellMatrix d)=(d:ℂ) • (1 : Matrix (BellLabel d) (BellLabel d) ℂ) := by
  ext u v
  rw [Matrix.mul_apply]
  change (∑ x : Hubs d,star (bellCoeff d u x)*bellCoeff d v x)=_
  rw [bell_overlap]
  by_cases h : u=v <;> simp [h]

lemma bellMatrix_row_gram :
    (bellMatrix d)*(bellMatrix d)ᴴ=(d:ℂ) • (1 : Matrix (Hubs d) (Hubs d) ℂ) := by
  have hc : ((d:ℂ)⁻¹ • (bellMatrix d)ᴴ)*bellMatrix d=1 := by
    rw [smul_mul_assoc,bellMatrix_column_gram,inv_smul_smul₀ (dimension_ne_zero d)]
  have hr := (mul_eq_one_comm.mp hc)
  rw [mul_smul_comm] at hr
  have h := congrArg (fun M : Matrix (Hubs d) (Hubs d) ℂ => (d:ℂ) • M) hr
  simpa only [smul_inv_smul₀ (dimension_ne_zero d)] using h

def outer {X : Type*} (a b : X→ℂ) : Matrix X X ℂ := fun i j => a i*star (b j)

def bellProjector (u : BellLabel d) : Matrix (Hubs d) (Hubs d) ℂ :=
  (d:ℂ)⁻¹ • outer (bellCoeff d u) (bellCoeff d u)

theorem bellProjector_isHermitian (u : BellLabel d) : (bellProjector d u)ᴴ=bellProjector d u := by
  ext x y
  simp [bellProjector,outer,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

lemma outer_mul_outer {X : Type*} [Fintype X] (a b c e : X→ℂ) :
    outer a b * outer c e = (∑ x, star (b x)*c x) • outer a e := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ x, (a i*star (b x))*(c x*star (e j))) =
    (∑ x, star (b x)*c x)*(a i*star (e j))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => by ring)

theorem bellProjector_mul (u v : BellLabel d) :
    bellProjector d u*bellProjector d v=if u=v then bellProjector d u else 0 := by
  unfold bellProjector
  rw [smul_mul_assoc,mul_smul_comm,outer_mul_outer,bell_overlap]
  by_cases h : u=v
  · subst v
    rw [if_pos rfl,if_pos rfl,inv_smul_smul₀ (dimension_ne_zero d)]
  · rw [if_neg h,if_neg h,zero_smul,smul_zero,smul_zero]

/-- These are the full d² projectors, not only an orthogonal
subcollection. -/
theorem bellProjector_sum : (∑ u : BellLabel d, bellProjector d u)=1 := by
  ext x y
  have h := congrArg (fun M : Matrix (Hubs d) (Hubs d) ℂ => M x y) (bellMatrix_row_gram d)
  change (∑ u : BellLabel d, bellCoeff d u x*star (bellCoeff d u y)) =
    (d:ℂ)*(1 : Matrix (Hubs d) (Hubs d) ℂ) x y at h
  simp only [bellProjector,Matrix.sum_apply,Matrix.smul_apply,outer,smul_eq_mul,← Finset.mul_sum]
  rw [h,← mul_assoc,inv_mul_cancel₀ (dimension_ne_zero d),one_mul]

#print axioms bellProjector_mul
#print axioms bellProjector_sum

end
end FastScramblers
