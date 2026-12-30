module

public import Witness.ProjectiveNineOrder
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

local instance primeThreeNineCoefficients : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A computable coefficient is the pair of coordinates in 1,t, with
t²=-1. The operations below are not the product ring operations. -/
abbrev NineCoeff := ZMod 3 × ZMod 3

namespace NineCoeff

def fromDigit (i : ℕ) : NineCoeff := ((i%3 : ℕ),(i/3 : ℕ))
def zero : NineCoeff := (0,0)
def one : NineCoeff := (1,0)
def add (a b : NineCoeff) : NineCoeff := (a.1+b.1,a.2+b.2)
def neg (a : NineCoeff) : NineCoeff := (-a.1,-a.2)
def sub (a b : NineCoeff) : NineCoeff := add a (neg b)
def mul (a b : NineCoeff) : NineCoeff :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

noncomputable def eval (t : FieldNine) (z : NineCoeff) : FieldNine :=
  algebraMap (ZMod 3) FieldNine z.1 + algebraMap (ZMod 3) FieldNine z.2*t

@[simp] theorem eval_zero (t : FieldNine) : eval t zero = 0 := by simp [eval,zero]
@[simp] theorem eval_one (t : FieldNine) : eval t one = 1 := by simp [eval,one]

@[simp] theorem eval_add (t : FieldNine) (a b : NineCoeff) :
    eval t (add a b) = eval t a + eval t b := by
  simp only [eval,add,map_add]
  ring

@[simp] theorem eval_neg (t : FieldNine) (a : NineCoeff) :
    eval t (neg a) = -eval t a := by
  simp only [eval,neg,map_neg]
  ring

@[simp] theorem eval_sub (t : FieldNine) (a b : NineCoeff) :
    eval t (sub a b) = eval t a - eval t b := by
  simp [sub,sub_eq_add_neg]

theorem eval_mul (t : FieldNine) (ht : t^2 = -1) (a b : NineCoeff) :
    eval t (mul a b) = eval t a * eval t b := by
  simp only [eval,mul,map_add,map_sub,map_mul]
  linear_combination -(algebraMap (ZMod 3) FieldNine a.2 *
    algebraMap (ZMod 3) FieldNine b.2) * ht

theorem eval_injective (t : FieldNine) (ht : t^2 = -1) : Function.Injective (eval t) := by
  intro ⟨a,b⟩ ⟨c,d⟩ he
  let f := algebraMap (ZMod 3) FieldNine
  change f a + f b*t = f c + f d*t at he
  have hf := f.injective
  have hLin : f (a-c) + f (b-d)*t=0 := by
    simp only [map_sub]
    linear_combination he
  have hBD : b=d := by
    by_contra hne
    have h0 : f (b-d) ≠ 0 := fun hz => hne (sub_eq_zero.mp (hf (hz.trans (map_zero f).symm)))
    let u := (c-a)/(b-d)
    have hu : f u = t := by
      rw [show f u = f (c-a)/f (b-d) from map_div₀ f _ _]
      apply (div_eq_iff h0).mpr
      simp only [map_sub] at hLin ⊢
      linear_combination -hLin
    have hu2 : u^2=-1 := by
      apply hf
      rw [map_pow, hu, ht, map_neg, map_one]
    have noRoot : ∀ z : ZMod 3, z^2 ≠ -1 := by decide +kernel
    exact noRoot u hu2
  subst d
  have hAC : a=c := by
    apply hf
    exact add_right_cancel he
  subst c
  rfl

/-- The quadratic basis is realized in Mathlib's actual field of order nine. -/
theorem exists_square_neg_one : ∃ t : FieldNine, t^2=-1 := by
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := FieldNineˣ)).mp inferInstance
  have hu8 : orderOf u = 8 := by
    rw [hu,Nat.card_units,fieldNine_card]
  let t := ((u:FieldNineˣ):FieldNine)^2
  have hp : ((u:FieldNineˣ)^8)=1 := hu8 ▸ pow_orderOf_eq_one u
  have hp' : ((u:FieldNineˣ):FieldNine)^8=1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun x : FieldNineˣ => (x:FieldNine)) hp
  have hOne : (((u:FieldNineˣ):FieldNine)^4)^2=1 := by rw [← pow_mul]; exact hp'
  rcases sq_eq_one_iff.mp hOne with h | h
  · have hpow : u^4=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using h)
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [hu8] at hd
    norm_num at hd
  · refine ⟨t,?_⟩
    rw [show t^2 = ((u:FieldNineˣ):FieldNine)^4 from (pow_mul _ 2 2).symm]
    exact h

end NineCoeff

#print axioms NineCoeff.eval_injective
#print axioms NineCoeff.exists_square_neg_one

end HS.AlmostSimple
