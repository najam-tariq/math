import NT.RepresentationTheory.PermutationPolytopes.StableRelations
import Mathlib.Analysis.Complex.Basic

namespace PermutationPolytope

open scoped BigOperators
open Finset

noncomputable section

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddAction G Y]

omit [Fintype G] in
theorem neg_vadd_eq_iff_action (g : G) (x y : Y) : (-g)+ᵥx=y ↔ g+ᵥy=x := by
  constructor
  · intro h
    rw [← h,← add_vadd,add_neg_cancel,zero_vadd]
  · intro h
    rw [← h,← add_vadd,neg_add_cancel,zero_vadd]

variable (R : Type*) [CommSemiring R]

/-- The real permutation representation, also defined over the complex
numbers for the same underlying finite action. -/
def actionLinear (g : G) : (Y → R) →ₗ[R] (Y → R) where
  toFun f := fun x => f ((-g)+ᵥx)
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl

def actionRepresentation : Representation R (Multiplicative G) (Y → R) where
  toFun g := actionLinear R (Multiplicative.toAdd g)
  map_one' := by ext; simp [actionLinear]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro f
    funext x
    change f ((-(Multiplicative.toAdd g + Multiplicative.toAdd h))+ᵥx) =
      f ((-Multiplicative.toAdd h)+ᵥ((-Multiplicative.toAdd g)+ᵥx))
    rw [neg_add_rev,add_vadd]

/-- An entry of the permutation matrix, indexed by target then source. -/
def entry (g : G) (x y : Y) : R := by
  classical
  exact if g+ᵥy=x then 1 else 0

def combinedEntry (a : G → R) (x y : Y) : R := ∑ g, a g * entry R g x y

theorem actionLinear_single [DecidableEq Y] (g : G) (x y : Y) :
    actionLinear R g (Pi.single y 1) x=entry R g x y := by
  classical
  by_cases h : g+ᵥy=x
  · have hh := (neg_vadd_eq_iff_action g x y).mpr h
    rw [entry,if_pos h]
    calc
      _ = Pi.single (M:=fun _ : Y => R) y (1:R) ((-g)+ᵥx) := rfl
      _ = Pi.single (M:=fun _ : Y => R) y (1:R) y :=
        congrArg (Pi.single (M:=fun _ : Y => R) y (1:R)) hh
      _ = 1 := Pi.single_eq_same y 1
  · have hh : (-g)+ᵥx≠y := mt (neg_vadd_eq_iff_action g x y).mp h
    simp [actionLinear,entry,h,Pi.single_eq_of_ne hh]

omit [Fintype G] in
theorem actionLinear_eq_sum [Fintype Y] (g : G) (f : Y → R) (x : Y) :
    actionLinear R g f x=∑ y, entry R g x y * f y := by
  classical
  rw [Finset.sum_eq_single ((-g)+ᵥx)]
  · have hh : g+ᵥ((-g)+ᵥx)=x := by rw [← add_vadd,add_neg_cancel,zero_vadd]
    simp [actionLinear,entry,hh]
  · intro y _ hy
    have hh : g+ᵥy≠x := fun h => hy ((neg_vadd_eq_iff_action g x y).mpr h).symm
    simp [entry,hh]
  · simp

end

section Real
variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddAction G Y]
variable [Fintype Y] [DecidableEq Y]

-- Multiplicative G is a type synonym; equip it with the corresponding
-- finite index, to make the displayed sum over actual group elements.
local instance : Fintype (Multiplicative G) := inferInstanceAs (Fintype G)

theorem affineRelation_iff_entry (a : G → ℝ) :
    affineRelation (actionRepresentation (G:=G) (Y:=Y) ℝ)
      (fun g => a (Multiplicative.toAdd g)) ↔
      (∑ g, a g)=0 ∧ ∀ x y : Y, combinedEntry ℝ a x y=0 := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun x y => ?_⟩
    have he := congrFun (h (Pi.single y 1)) x
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at he
    change (∑ g : G, a g * actionLinear ℝ g (Pi.single y 1) x)=0 at he
    simpa only [actionLinear_single,combinedEntry] using he
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun f => ?_⟩
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    change (∑ g : G, a g * actionLinear ℝ g f x)=0
    simp_rw [actionLinear_eq_sum,mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ y, combinedEntry ℝ a x y * f y)=0
    simp [h]

omit [Fintype Y] in
theorem combinedEntry_complex_zero_iff (a : G → ℂ) (x y : Y) :
    combinedEntry ℂ a x y=0 ↔
      combinedEntry ℝ (Complex.re ∘ a) x y=0 ∧
      combinedEntry ℝ (Complex.im ∘ a) x y=0 := by
  classical
  have hr : (combinedEntry ℂ a x y).re=combinedEntry ℝ (Complex.re ∘ a) x y := by
    simp only [combinedEntry,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g +ᵥ y=x <;> simp [entry,h]
  have hi : (combinedEntry ℂ a x y).im=combinedEntry ℝ (Complex.im ∘ a) x y := by
    simp only [combinedEntry,Complex.im_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g +ᵥ y=x <;> simp [entry,h]
  rw [← hr,← hi]
  exact Complex.ext_iff

/-- Stable equivalence preserves the vanishing of complex coefficient
matrices for all coefficient families of total sum zero. -/
theorem stableEntry_complex_zero {Z : Type*} [AddAction G Z] [Fintype Z] [DecidableEq Z]
    (h : StablyEquivalent (actionRepresentation (G:=G) (Y:=Y) ℝ)
      (actionRepresentation (G:=G) (Y:=Z) ℝ))
    {a : G → ℂ} (ha : (∑ g, a g)=0) :
    (∀ x y : Y, combinedEntry ℂ a x y=0) ↔
      ∀ x y : Z, combinedEntry ℂ a x y=0 := by
  simp_rw [combinedEntry_complex_zero_iff]
  simp only [forall_and]
  have hr : (∑ g, (Complex.re ∘ a) g)=0 := by
    simpa only [Complex.re_sum,Complex.zero_re,Function.comp_apply] using congrArg Complex.re ha
  have hi : (∑ g, (Complex.im ∘ a) g)=0 := by
    simpa only [Complex.im_sum,Complex.zero_im,Function.comp_apply] using congrArg Complex.im ha
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨((affineRelation_iff_entry _).mp ((stable_affineRelation h _).mp
      ((affineRelation_iff_entry _).mpr ⟨hr,h₁⟩))).2,
      ((affineRelation_iff_entry _).mp ((stable_affineRelation h _).mp
        ((affineRelation_iff_entry _).mpr ⟨hi,h₂⟩))).2⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨((affineRelation_iff_entry _).mp ((stable_affineRelation h _).mpr
      ((affineRelation_iff_entry _).mpr ⟨hr,h₁⟩))).2,
      ((affineRelation_iff_entry _).mp ((stable_affineRelation h _).mpr
        ((affineRelation_iff_entry _).mpr ⟨hi,h₂⟩))).2⟩

#print axioms affineRelation_iff_entry
#print axioms stableEntry_complex_zero

end Real
end PermutationPolytope
