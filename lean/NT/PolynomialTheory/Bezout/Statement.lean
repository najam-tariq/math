import Mathlib

open Polynomial

namespace FiskBezout

abbrev RPoly := ℝ[X]
abbrev BiPoly := Polynomial RPoly
abbrev BezPoly := Polynomial BiPoly

/-- A bivariate polynomial has real coefficients, with x the outer variable. -/
noncomputable def coeffXY (p : BiPoly) (i j : ℕ) : ℝ := (p.coeff i).coeff j

def exactTotalDegree (p : BiPoly) (n : ℕ) : Prop :=
  (∀ i j, n < i+j → coeffXY p i j = 0) ∧
  ∃ i j, i+j=n ∧ coeffXY p i j ≠ 0

noncomputable def fixedY (p : BiPoly) (y : ℝ) : RPoly :=
  p.map (Polynomial.evalRingHom y)

noncomputable def fixedX (p : BiPoly) (x : ℝ) : RPoly :=
  p.eval (Polynomial.C x)

noncomputable def evalXY (p : BiPoly) (x y : ℂ) : ℂ :=
  p.eval₂ (Polynomial.eval₂RingHom Complex.ofRealHom y) x

/-- The substitution and coefficient conditions of Fisk's P₂^pos. -/
def PPos2 (p : BiPoly) : Prop :=
  (∀ s : ℝ, (fixedY p s).Splits ∧ (fixedX p s).Splits) ∧
  ∃ n, exactTotalDegree p n ∧ ∀ i j, i+j ≤ n → 0 < coeffXY p i j

noncomputable def asU (p : BiPoly) : BezPoly := p.map (Polynomial.C : RPoly →+* BiPoly)
noncomputable def asV (p : BiPoly) : BezPoly := Polynomial.C p

noncomputable def U : BezPoly := X
noncomputable def V : BezPoly := C (X : BiPoly)
noncomputable def liftY (p : RPoly) : BezPoly := C (C p)

def BezoutIdentity (p q : BiPoly) (B : BezPoly) : Prop :=
  asV p * asU q - asU p * asV q = (U-V) * B

noncomputable def bezoutEntry (B : BezPoly) (i j : ℕ) : RPoly := (B.coeff i).coeff j

def Hurwitz (p : RPoly) : Prop := ∀ z : ℂ, 0 < z.re → p.eval₂ Complex.ofRealHom z ≠ 0

theorem U_sub_V_nonzero : U-V ≠ 0 := by
  intro h
  have he := congrArg (fun p : BezPoly => p.coeff 1) h
  simp [U,V] at he

theorem bezout_unique {p q : BiPoly} {A B : BezPoly}
    (hA : BezoutIdentity p q A) (hB : BezoutIdentity p q B) : A=B :=
  mul_left_cancel₀ U_sub_V_nonzero (hA.symm.trans hB)

/-- In Question 210 (v2 Question 190) use the coefficient matrix with row
and column bounds given by the largest x-degree of the two inputs.
The quotient is specified by its polynomial identity, and is unique. -/
def Question210 : Prop :=
  ∀ p q : BiPoly, PPos2 p → PPos2 q → ∀ B : BezPoly, BezoutIdentity p q B →
    ∀ i j, i < max p.natDegree q.natDegree → j < max p.natDegree q.natDegree →
      Hurwitz (bezoutEntry B i j)

end FiskBezout
