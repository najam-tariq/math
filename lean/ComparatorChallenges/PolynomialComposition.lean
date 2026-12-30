/- Frozen reference for family 008. Keep separate from the candidate import graph. -/
import Mathlib
import NT.PolynomialTheory.PolynomialComposition.Closure
import NT.PolynomialTheory.PolynomialComposition.Input
import NT.PolynomialTheory.PolynomialComposition.Statement

open Polynomial

namespace FiskComposition

def f {R : Type*} [CommRing R] (x u v w : R) : R :=
  (10 * x + 200 + 10 * u + v + w) *
    (10 * x + u + 10 * v + w) * (10 * x + u + v + 10 * w)

def g {R : Type*} [CommRing R] (y : R) : R := 1 + y
def q {R : Type*} [CommRing R] (y : R) : R := (1 + y) ^ 2

theorem f_stable (x u v w : ℂ) (hx : 0 ≤ x.im) (hu : 0 ≤ u.im)
    (hv : 0 ≤ v.im) (hw : 0 ≤ w.im)
    (hp : 0 < x.im + u.im + v.im + w.im) : f x u v w ≠ 0 := by
  have h₁ : (10 * x + 200 + 10 * u + v + w).im > 0 := by
    simp [Complex.add_im, Complex.mul_im]
    linarith
  have h₂ : (10 * x + u + 10 * v + w).im > 0 := by
    simp [Complex.add_im, Complex.mul_im]
    linarith
  have h₃ : (10 * x + u + v + 10 * w).im > 0 := by
    simp [Complex.add_im, Complex.mul_im]
    linarith
  unfold f
  apply mul_ne_zero (mul_ne_zero _ _) _ <;>
    intro h <;> simp_all

theorem g_q_roots (z : ℂ) : (g z = 0 ↔ z = -1) ∧ (q z = 0 ↔ z = -1) := by
  simp only [g, q, pow_eq_zero_iff (by decide : 2 ≠ 0)]
  exact ⟨⟨by intro h; linear_combination h, by rintro rfl; ring⟩,
    ⟨by intro h; linear_combination h, by rintro rfl; ring⟩⟩

theorem coefficient_two (x : ℝ) :
    (f (C x) (q (X : ℝ[X])) (g X) (g X)).coeff 2 =
      12 * (10 * x + 12)^2 + 1141 * (10 * x + 12) + 33800 := by
  let t := 10 * x + 12
  have h : f (C x) (q (X : ℝ[X])) (g X) (g X) =
    C ((t + 200) * t^2) + C (26*t*(t+200) + 22*t^2) * X +
      C (12*t^2 + 1141*t + 33800) * X^2 +
      C (26*(t+200) + 22*(169 + 2*t) + 260*t) * X^3 +
      C ((t+200) + 22*26 + 10*(169 + 2*t)) * X^4 +
      C 282 * X^5 + C 10 * X^6 := by
    simp only [f, q, g, t, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [h]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num [t]

theorem no_real_root (x : ℝ) :
    (f (C x) (q (X : ℝ[X])) (g X) (g X)).coeff 2 > 0 := by
  rw [coefficient_two]
  have h : 48 * (12 * (10 * x + 12)^2 + 1141 * (10 * x + 12) + 33800) =
      (24 * (10 * x + 12) + 1141)^2 + 320519 := by ring
  nlinarith [sq_nonneg (24 * (10*x+12) + 1141)]

#print axioms f_stable
#print axioms g_q_roots
#print axioms coefficient_two
#print axioms no_real_root

/-- Shift the first input by the center of the quadratic. The shift does not
change the leading form of the multivariate input. -/
noncomputable def shiftedComposition : Polynomial (Polynomial ℝ) :=
  f (C ((X : ℝ[X]) - C (1429 / 240))) (q X) (g X) (g X)

theorem shiftedCoefficient_eq : shiftedComposition.coeff 2 = centeredCoefficient := by
  apply Polynomial.funext
  intro x
  have hmap : shiftedComposition.map (Polynomial.evalRingHom x) =
      f (C (x - 1429 / 240)) (q (X : ℝ[X])) (g X) (g X) := by
    simp [shiftedComposition, f, q, g]
  change Polynomial.evalRingHom x (shiftedComposition.coeff 2) = _
  rw [← Polynomial.coeff_map, hmap, coefficient_two]
  simp [centeredCoefficient]
  ring

theorem shiftedCoefficient_outside_polynomial_closure :
    ¬ ∃ u : ℕ → ℝ[X], (∀ j, (u j).Splits) ∧
      (∀ k, Filter.Tendsto (fun j => (u j).coeff k) Filter.atTop
        (nhds ((shiftedComposition.coeff 2).coeff k))) := by
  rw [shiftedCoefficient_eq]
  exact centeredCoefficient_not_limit

#print axioms shiftedCoefficient_outside_polynomial_closure


theorem g_inPPos : InPPos (g (X : ℝ[X])) := by
  have he : g (X : ℝ[X]) = X + C 1 := by simp [g, add_comm]
  rw [he]
  refine ⟨Splits.X_add_C 1, ?_⟩
  rw [natDegree_X_add_C]
  intro k hk
  interval_cases k <;> norm_num [coeff_add, coeff_X, coeff_C, coeff_one]

theorem q_inPPos : InPPos (q (X : ℝ[X])) := by
  have he : q (X : ℝ[X]) = (X + C 1)^2 := by simp [q, add_comm]
  rw [he]
  refine ⟨(Splits.X_add_C 1).pow 2, ?_⟩
  rw [natDegree_pow_X_add_C]
  have hf : (X + C (1 : ℝ))^2 = (C 1 + C 2 * X + X^2 : ℝ[X]) := by
    simp only [map_one, map_ofNat]
    ring
  rw [hf]
  intro k hk
  interval_cases k <;> norm_num [coeff_add, coeff_X_pow, coeff_C, coeff_C_mul_X, coeff_one]

theorem eval_shiftedInput (z : Fin 4 → ℂ) :
    mvFunction shiftedInput z = f (z 0 - 1429/240) (z 1) (z 2) (z 3) := by
  change MvPolynomial.eval₂Hom Complex.ofRealHom z shiftedInput = _
  simp only [shiftedInput, affine, map_mul, map_add,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  have h2 : ((0 : Fin 2).succ).succ = (2 : Fin 4) := by decide
  have h3 : (((0 : Fin 1).succ).succ).succ = (3 : Fin 4) := by decide
  have a0 : aweights 0 = 10 := rfl
  have a1 : aweights 1 = 10 := rfl
  have a2 : aweights 2 = 1 := rfl
  have a3 : aweights 3 = 1 := rfl
  have b0 : bweights 0 = 10 := rfl
  have b1 : bweights 1 = 1 := rfl
  have b2 : bweights 2 = 10 := rfl
  have b3 : bweights 3 = 1 := rfl
  have c0 : cweights 0 = 10 := rfl
  have c1 : cweights 1 = 1 := rfl
  have c2 : cweights 2 = 1 := rfl
  have c3 : cweights 3 = 10 := rfl
  simp only [map_zero, h1, h2, h3]
  simp only [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, map_ofNat, map_one]
  norm_num [f]
  ring

noncomputable def complexComposition (x : ℂ) : ℂ[X] :=
  f (C (x - 1429/240)) (q X) (g X) (g X)

noncomputable def powerCoefficients (k : ℕ) (x : ℂ) : ℂ :=
  (complexComposition x).coeff k

noncomputable def chosenInputs (i : Fin 3) : ℝ[X] :=
  if i = 0 then q X else g X

theorem chosenInputs_inPPos (i : Fin 3) : InPPos (chosenInputs i) := by
  unfold chosenInputs
  split_ifs <;> first | exact q_inPPos | exact g_inPPos

theorem expand_witness (x y : ℂ) :
    HasSum (fun k : ℕ => powerCoefficients k x * y^k)
      (mvFunction shiftedInput (Fin.cons x (fun i : Fin 3 => polyFunction (chosenInputs i) y))) := by
  have h : mvFunction shiftedInput
      (Fin.cons x (fun i : Fin 3 => polyFunction (chosenInputs i) y)) =
      (complexComposition x).eval y := by
    rw [eval_shiftedInput]
    change f (x - 1429/240) (polyFunction (chosenInputs 0) y)
      (polyFunction (chosenInputs 1) y) (polyFunction (chosenInputs 2) y) = _
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    norm_num [polyFunction, chosenInputs, complexComposition, f, q, g, h2,
      Polynomial.eval₂_pow]
  rw [h, Polynomial.eval_eq_sum, Polynomial.sum]
  exact hasSum_sum_of_ne_finset_zero (fun k hk => by
    simp [powerCoefficients, notMem_support_iff.mp hk])

theorem output_coefficient_two :
    powerCoefficients 2 = polyFunction (shiftedComposition.coeff 2) := by
  funext z
  let E : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom z
  have hm : shiftedComposition.map E = complexComposition z := by
    simp [shiftedComposition, complexComposition, f, q, g, E]
  change (complexComposition z).coeff 2 = E (shiftedComposition.coeff 2)
  rw [← hm, Polynomial.coeff_map]

theorem polyFunction_injective : Function.Injective polyFunction := by
  intro p q h
  apply Polynomial.funext
  intro x
  have h' := congrFun h (Complex.ofRealHom x)
  change p.eval₂ Complex.ofRealHom (Complex.ofRealHom x) =
    q.eval₂ Complex.ofRealHom (Complex.ofRealHom x) at h'
  rw [Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply] at h'
  exact Complex.ofReal_injective h'

/-- Even pointwise real convergence under the fixed-degree hypothesis
implies membership in the coefficientwise polynomial closure. -/
theorem polynomialClosureOne_of_pointwise {f : ℂ → ℂ}
    (h : ∃ p : ℝ[X], polyFunction p = f ∧
      ∃ D : ℕ, 0 < D ∧ ∃ u : ℕ → ℝ[X],
        (∀ n, (u n).natDegree = D ∧ (u n).Splits ∧ 0 < (u n).leadingCoeff) ∧
        (∀ x : ℝ, Filter.Tendsto (fun n => (u n).eval x) Filter.atTop (nhds (p.eval x)))) :
    PolynomialClosureOne f := by
  obtain ⟨p, hp, D, hD, u, hu, hlim⟩ := h
  exact ⟨p, hp, D, hD, u, hu, coeff_tendsto_of_bounded_degree
    (fun n => le_of_eq (hu n).1) hlim⟩

/-- The universal first assertion already fails with one remaining variable. -/
theorem fisk_conjecture_10_100_one_part_one_false : ¬ Conjecture10100OnePartOne := by
  intro h
  obtain ⟨p, hp, D, _, u, hu, hconv⟩ := h 3 (mvFunction shiftedInput)
    (fun i => polyFunction (chosenInputs i)) powerCoefficients
    (poly_mem_analytic_input shiftedInput_inP)
    (fun i => poly_mem_analytic_pos (chosenInputs_inPPos i)) expand_witness 2
  rw [output_coefficient_two] at hp
  have he : p = shiftedComposition.coeff 2 := polyFunction_injective hp
  subst p
  exact shiftedCoefficient_outside_polynomial_closure ⟨u, fun j => (hu j).2.1, hconv⟩

#print axioms polynomialClosureOne_of_pointwise
#print axioms fisk_conjecture_10_100_one_part_one_false

end FiskComposition
