module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Matrix
open scoped MatrixGroups commutatorElement

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

private theorem val_mul (a b : SL(2,K)) : (a*b).val = a.val * b.val := rfl

/-- The upper and lower elementary unipotent matrices. -/
def upper (b : K) : SL(2,K) := ⟨!![1,b;0,1],by simp⟩

def lower (b : K) : SL(2,K) := ⟨!![1,0;b,1],by simp⟩

def diagonal (a : Kˣ) : SL(2,K) :=
  ⟨!![(a : K),0;0,((a⁻¹ : Kˣ) : K)],by simp⟩

def swapLines (a : Kˣ) : SL(2,K) :=
  ⟨!![0,(a : K);-((a⁻¹ : Kˣ) : K),0],by simp⟩

theorem upper_zero : upper (0 : K) = 1 := by
  apply Subtype.ext
  exact Matrix.one_fin_two.symm

theorem upper_add (x y : K) : upper (x+y) = upper x * upper y := by
  apply Subtype.ext
  simp [upper,SpecialLinearGroup.coe_mul,add_comm]

theorem upper_neg (x : K) : upper (-x) = (upper x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← upper_add,neg_add_cancel,upper_zero]

theorem swapLines_in_generators (a : Kˣ) :
    swapLines a = upper (a:K) * lower (-((a⁻¹ : Kˣ):K)) * upper (a:K) := by
  apply Subtype.ext
  simp [swapLines,upper,lower,SpecialLinearGroup.coe_mul]

theorem diagonal_in_swaps (a : Kˣ) :
    diagonal a = swapLines a * swapLines (-1) := by
  apply Subtype.ext
  simp [diagonal,swapLines,SpecialLinearGroup.coe_mul]

theorem swapLines_mul_upper (b : K) :
    swapLines (1 : Kˣ) * upper b = lower (-b) * swapLines 1 := by
  apply Subtype.ext
  simp [swapLines,upper,lower,SpecialLinearGroup.coe_mul]

/-- Every determinant-one matrix with nonzero top left entry admits
the elementary lower-diagonal-upper elimination. -/
private theorem elimination_nonzero {a b c d : K} (h : a*d-b*c=1) (ha : a ≠ 0) :
    (Matrix.SpecialLinearGroup.mk !![a,b;c,d] (by rwa [det_fin_two_of]) : SL(2,K)) =
      lower (c*a⁻¹) * diagonal (Units.mk0 a ha) * upper (a⁻¹*b) := by
  have hd : d = (1+b*c)*a⁻¹ := by
    apply (mul_left_inj' ha).mp
    rw [mul_assoc,inv_mul_cancel₀ ha,mul_one]
    linear_combination h
  apply Subtype.ext
  simp [lower,diagonal,upper,SpecialLinearGroup.coe_mul,Units.val_mk0,
    Units.val_inv_eq_inv_val]
  have h1 : a * (a⁻¹*b) = b := by rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  have h2 : c * a⁻¹ * a = c := by rw [mul_assoc,inv_mul_cancel₀ ha,mul_one]
  simp [h1,h2,hd]
  ring

/-- The two elementary root subgroups generate SL₂. -/
theorem eq_top_of_upper_lower (N : Subgroup (SL(2,K)))
    (hu : ∀ x, upper x ∈ N) (hl : ∀ x, lower x ∈ N) : N = ⊤ := by
  have hw (a : Kˣ) : swapLines a ∈ N := by
    rw [swapLines_in_generators]
    exact N.mul_mem (N.mul_mem (hu _) (hl _)) (hu _)
  have hd (a : Kˣ) : diagonal a ∈ N := by
    rw [diagonal_in_swaps]
    exact N.mul_mem (hw _) (hw _)
  have hnonzero (g : SL(2,K)) (hg : g 0 0 ≠ 0) : g ∈ N := by
    induction g using SpecialLinearGroup.fin_two_induction with
    | h a b c d h =>
      change a ≠ 0 at hg
      rw [elimination_nonzero h hg]
      exact N.mul_mem (N.mul_mem (hl _) (hd _)) (hu _)
  apply top_unique
  intro g _
  by_cases hg : g 0 0 = 0
  · have hc : g 1 0 ≠ 0 := by
      intro hz
      have he := g.prop
      rw [Matrix.det_fin_two] at he
      change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at he
      simp [hg,hz] at he
    have hwg : (swapLines (1 : Kˣ) * g).val 0 0 ≠ 0 := by
      change ((swapLines (1 : Kˣ)).val * g.val) 0 0 ≠ 0
      simpa [Matrix.mul_apply,Fin.sum_univ_two,swapLines] using hc
    have hm := N.mul_mem (N.inv_mem (hw 1)) (hnonzero _ hwg)
    simpa using hm
  · exact hnonzero g hg

/-- Conjugation by a matrix fixing the first coordinate line preserves
the upper root subgroup and scales its parameter by the top-left square. -/
theorem upperTriangular_mul_upper (g : SL(2,K)) (hg : g 1 0 = 0) (x : K) :
    g * upper x = upper (g 0 0 ^ 2*x) * g := by
  obtain ⟨a,b,ha,rfl⟩ := SpecialLinearGroup.fin_two_exists_eq_mk_of_apply_zero_one_eq_zero g hg
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul,upper]
  change !![a,b;0,a⁻¹] * !![1,x;0,1] = !![1,a^2*x;0,1] * !![a,b;0,a⁻¹]
  simp only [Matrix.mul_fin_two,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  have hsq : a^2*x*a⁻¹ = a*x := by
    calc
      a^2*x*a⁻¹ = (a*a⁻¹)*(a*x) := by ring
      _ = a*x := by simp [ha]
  rw [hsq,add_comm (a*x) b]

def upperRoot (K : Type*) [Field K] : Subgroup (SL(2,K)) where
  carrier := Set.range upper
  one_mem' := ⟨0,upper_zero⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,upper_add _ _⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨-x,upper_neg _⟩

theorem upperRoot_commutative : IsMulCommutative (upperRoot K) where
  is_comm := ⟨fun u v => by
    obtain ⟨x,hx⟩ := u.property
    obtain ⟨y,hy⟩ := v.property
    apply Subtype.ext
    change u.val * v.val = v.val * u.val
    rw [← hx,← hy,← upper_add,← upper_add,add_comm]⟩

theorem commutator_eq_top_of_square_ne_one (a : Kˣ) (ha : (a:K)^2 ≠ 1) :
    commutator (SL(2,K)) = ⊤ := by
  let N := commutator (SL(2,K))
  have hu (x : K) : upper x ∈ N := by
    let t := x / ((a:K)^2-1)
    let g := diagonal a
    have hm : ⁅g, upper t⁆ ∈ N :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hg : g 1 0 = 0 := rfl
    rw [commutatorElement_def,upperTriangular_mul_upper g hg, mul_inv_cancel_right,
      ← upper_neg,← upper_add] at hm
    have he : g 0 0 ^ 2*t + -t = x := by
      change (a:K)^2*t + -t = x
      rw [← sub_eq_add_neg,← sub_one_mul]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr ha)
    rwa [he] at hm
  apply eq_top_of_upper_lower N hu
  intro x
  have hm := (inferInstance : N.Normal).conj_mem (upper (-x)) (hu _) (swapLines 1)
  rw [swapLines_mul_upper,mul_inv_cancel_right,neg_neg] at hm
  exact hm

#print axioms eq_top_of_upper_lower
#print axioms commutator_eq_top_of_square_ne_one

end HS.AlmostSimple.RankTwo
