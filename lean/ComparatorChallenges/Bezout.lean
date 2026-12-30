/- Frozen reference for family 010. Keep separate from the candidate import graph. -/
import NT.PolynomialTheory.Bezout.Joint

open Polynomial

namespace FiskBezout

noncomputable def constantEntry : RPoly := C (-29)+C 6*X-C 45*X^2
noncomputable def bezPolynomial : BezPoly :=
  liftY constantEntry - liftY (C 9+C 9*X)*(U+V)-liftY (C 5)*U*V

theorem actual_bezoutian : BezoutIdentity fp gp bezPolynomial := by
  unfold BezoutIdentity fp gp bezPolynomial constantEntry asU asV liftY U V
  simp_rw [qform_expansion]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,Polynomial.C_add,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_sub]
  norm_num [Polynomial.C_ofNat]
  ring

theorem actual_constant_entry : bezoutEntry bezPolynomial 0 0 = constantEntry := by
  simp [bezoutEntry,bezPolynomial,liftY,U,V,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
    Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C]

theorem actual_entry_eval (y : ℂ) : (bezoutEntry bezPolynomial 0 0).eval₂ Complex.ofRealHom y =
    bez 0 0 y := by
  rw [actual_constant_entry]
  simp [constantEntry,bez,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_sub,
    Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]

theorem question210_false : ¬ Question210 := by
  intro h
  have hn : 0 < max fp.natDegree gp.natDegree := by
    unfold fp gp
    rw [qform_xdegree,qform_xdegree]
    norm_num
  have he := h fp gp fp_qualifies gp_qualifies bezPolynomial actual_bezoutian 0 0 hn hn
  exact he w bez_constant_has_right_half_plane_zero.1
    ((actual_entry_eval w).trans bez_constant_has_right_half_plane_zero.2)

#print axioms question210_false

end FiskBezout
