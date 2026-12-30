import NT.Shared.KontsevichIntegrals.HermitianDensity
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace KontsevichPotential

open MvPolynomial Matrix MeasureTheory
open scoped Matrix BigOperators NNReal

noncomputable section

variable {n : ℕ}

@[simp] theorem evaluatedHermitian_diag (x : Coord n → ℝ) (i : Fin n) :
    evaluatedHermitian n x i i=(x (.inl i):ℂ) := by
  change eval (fun c => (x c:ℂ)) (hermitianEntry i i)=_
  simp [diagVar]

theorem evaluatedHermitian_upper (x : Coord n → ℝ) {i j : Fin n} (h : i<j) :
    evaluatedHermitian n x i j=(x (.inr (⟨(i,j),h⟩,false)):ℂ) +
      Complex.I*(x (.inr (⟨(i,j),h⟩,true)):ℂ) := by
  change eval (fun c => (x c:ℂ)) (hermitianEntry i j)=_
  rw [hermitianEntry_upper h]
  simp [realVar,imagVar]

theorem evaluatedHermitian_lower (x : Coord n → ℝ) {i j : Fin n} (h : i<j) :
    evaluatedHermitian n x j i=(x (.inr (⟨(i,j),h⟩,false)):ℂ) -
      Complex.I*(x (.inr (⟨(i,j),h⟩,true)):ℂ) := by
  change eval (fun c => (x c:ℂ)) (hermitianEntry j i)=_
  rw [hermitianEntry_lower h]
  simp [realVar,imagVar]

theorem evaluatedHermitian_isHermitian (x : Coord n → ℝ) :
    (evaluatedHermitian n x).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (evaluatedHermitian n x j i)=evaluatedHermitian n x i j
  by_cases h : i=j
  · subst j
    simp
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [evaluatedHermitian_lower x hlt,evaluatedHermitian_upper x hlt]
      simp [Complex.conj_I,Complex.conj_ofReal]
    · rw [evaluatedHermitian_upper x hgt,evaluatedHermitian_lower x hgt]
      simp [Complex.conj_I,Complex.conj_ofReal,sub_eq_add_neg]

def takeCoordinates (X : Matrix (Fin n) (Fin n) ℂ) : Coord n → ℝ :=
  Sum.elim (fun i => (X i i).re) fun p =>
    if p.2 then (X p.1.val.1 p.1.val.2).im else (X p.1.val.1 p.1.val.2).re

/-- The chart covers the full real space of Hermitian matrices, with no
restriction on the real and imaginary upper-triangular coordinates. -/
theorem evaluatedHermitian_takeCoordinates {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : evaluatedHermitian n (takeCoordinates X)=X := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    rw [evaluatedHermitian_diag]
    exact Complex.conj_eq_iff_re.mp (hX.apply i i)
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [evaluatedHermitian_upper _ hlt]
      simpa [takeCoordinates,mul_comm] using Complex.re_add_im (X i j)
    · rw [evaluatedHermitian_lower _ hgt]
      have hc := congrArg (star : ℂ → ℂ) (Complex.re_add_im (X j i))
      have he := hc.trans (hX.apply i j)
      simpa [takeCoordinates,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,
        mul_comm,sub_eq_add_neg] using he

theorem takeCoordinates_evaluatedHermitian (x : Coord n → ℝ) :
    takeCoordinates (evaluatedHermitian n x)=x := by
  funext c
  rcases c with i | ⟨e,b⟩
  · simp [takeCoordinates]
  · rcases e with ⟨⟨i,j⟩,h⟩
    cases b <;> simp [takeCoordinates,evaluatedHermitian_upper x h,Complex.mul_re,Complex.mul_im]

private theorem eval_linear_trace (x : Coord n → ℝ) :
    eval (fun i => (x i:ℂ)) (linearObservable traceWeight)=(evaluatedHermitian n x).trace := by
  rw [← trace_linearObservable n,AddMonoidHom.map_trace]
  rfl

private theorem eval_cubic_trace (x : Coord n → ℝ) :
    eval (fun i => (x i:ℂ)) (traceCubic n)=((evaluatedHermitian n x)^3).trace := by
  rw [traceCubic_eq_trace,AddMonoidHom.map_trace]
  let E := eval (fun i : Coord n => (x i:ℂ))
  change (E.mapMatrix ((hermitianPoly n)^3)).trace=_
  rw [map_pow]
  rfl

/-- Each formal coefficient of the matrix series is the actual Hermitian
Gaussian mixed trace moment, with the source's phases and factorials. -/
theorem matrixTau_coefficient_integral (lam : Fin n → ℝ≥0) (a b : ℕ) :
    coefficient a b (matrixTau lam) =
      Complex.I^a*(-Complex.I/2)^b*
        (∫ x : Coord n → ℝ, (evaluatedHermitian n x).trace^a *
          ((evaluatedHermitian n x)^3).trace^b ∂gaussianProduct (coordinateVariance lam)) /
        ((a.factorial:ℂ)*(b.factorial:ℂ)) := by
  simp only [matrixTau,coefficient_wickTau,wickTauCoeff,wick_eq_integral,map_mul,map_pow,
    eval_linear_trace,eval_cubic_trace]

end

#print axioms evaluatedHermitian_takeCoordinates
#print axioms matrixTau_coefficient_integral

end KontsevichPotential
