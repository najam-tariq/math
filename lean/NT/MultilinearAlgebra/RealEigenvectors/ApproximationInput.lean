import NT.MultilinearAlgebra.RealEigenvectors.CriticalCharts
import NT.MultilinearAlgebra.RealEigenvectors.Interpolation
import Mathlib.Algebra.Polynomial.Eval.Degree

open MvPolynomial
open scoped BigOperators

namespace Qi.RealConstruction

abbrev Poly3 := MvPolynomial (Fin 3) ℝ
abbrev ChartPoly (i : Fin 3) := MvPolynomial (ChartIndex i) ℝ

noncomputable def polyLinear (v : R3) : Poly3 :=
  C (v 0)*X 0+C (v 1)*X 1+C (v 2)*X 2

@[simp] theorem eval_polyLinear (v x : R3) : eval x (polyLinear v)=dot v x := by
  simp [polyLinear,dot]

noncomputable def polyQ : Poly3 := X 0*X 0+X 1*X 1+X 2*X 2

@[simp] theorem eval_polyQ (x : R3) : eval x polyQ=dot x x := by
  simp [polyQ,dot]

theorem archivedAngle_degree : archivedAngle.natDegree ≤ 2 := interpolant_degree _ _

/-- The polynomial obtained by clearing the degree-two half-angle denominator. -/
noncomputable def polyP : Poly3 :=
  ∑ k ∈ Finset.range 3,
    C (archivedAngle.coeff k)*(polyLinear axis)^(2*k)*polyQ^(2-k)

theorem eval_polyP {x : R3} (hx : x ≠ 0) :
    eval x polyP=(dot x x)^2*archivedAngle.eval (angleArgument x) := by
  rw [polyP,Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr archivedAngle_degree),
    Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hQ := (dot_self_pos hx).ne'
  have hk' : k < 3 := Finset.mem_range.mp hk
  simp only [map_mul,map_pow,eval_C,eval_polyLinear,eval_polyQ,angleArgument]
  interval_cases k <;> norm_num <;> field_simp [hQ]

noncomputable def polyR : Poly3 := polyQ^4+polyP^2

theorem eval_polyR {x : R3} (hx : x ≠ 0) :
    eval x polyR=rationalDenominator archivedAngle.eval x := by
  simp [polyR,eval_polyP hx,rationalDenominator]

noncomputable def polyCross (a : R3) : Fin 3 → Poly3 :=
  ![C (a 1)*X 2-C (a 2)*X 1,
    C (a 2)*X 0-C (a 0)*X 2,
    C (a 0)*X 1-C (a 1)*X 0]

@[simp] theorem eval_polyCross (a x : R3) (j : Fin 3) :
    eval x (polyCross a j)=cross a x j := by
  fin_cases j
  · change eval x (C (a 1)*X 2-C (a 2)*X 1)=a 1*x 2-a 2*x 1
    simp
  · change eval x (C (a 2)*X 0-C (a 0)*X 2)=a 2*x 0-a 0*x 2
    simp
  · change eval x (C (a 0)*X 1-C (a 1)*X 0)=a 0*x 1-a 1*x 0
    simp

noncomputable def polyY (j : Fin 3) : Poly3 :=
  polyR*polyLinear axis*C (axis j) +
  (polyQ^4-polyP^2)*(X j-polyLinear axis*C (axis j)) -
  C 2*polyP*polyQ^2*polyCross axis j

theorem eval_polyY {x : R3} (hx : x ≠ 0) (j : Fin 3) :
    eval x (polyY j)=rationalNumerator archivedAngle.eval x j := by
  simp [polyY,polyR,eval_polyP hx,rationalNumerator,smul_eq_mul]

noncomputable def referenceNumeratorPoly : Poly3 := ∑ j, C (weights j)*(polyY j)^2

noncomputable def referenceDenominatorPoly : Poly3 := polyQ*polyR^2

noncomputable def interpolationNumeratorPoly (i : Fin 3) (v : R3) : Poly3 :=
  polyLinear v*polyLinear (planePoint i) *
    ∏ k ∈ Finset.univ.erase i,
      (polyQ-(polyLinear (planePoint k))^2)*C (separation i k)⁻¹

noncomputable def interpolationDenominatorPoly : Poly3 := polyQ^3

theorem eval_reference_poly {x : R3} (hx : x ≠ 0) :
    eval x referenceNumeratorPoly / eval x referenceDenominatorPoly=transportedScore x := by
  simpa [referenceNumeratorPoly,referenceDenominatorPoly,quadratic,eval_polyY hx,
    eval_polyR hx] using (transportedScore_rational hx).symm

theorem eval_interpolation_poly (i : Fin 3) (v : R3) {x : R3} (hx : x ≠ 0) :
    eval x (interpolationNumeratorPoly i v) / eval x interpolationDenominatorPoly =
      interpolation i v x := by
  simpa [interpolationNumeratorPoly,interpolationDenominatorPoly,
    interpolationNumerator,div_eq_mul_inv] using (interpolation_rational i v hx).symm

/-- Substitute 1 for coordinate i and keep the other coordinates. -/
noncomputable def restrictChart (i : Fin 3) : Poly3 →+* ChartPoly i :=
  eval₂Hom C fun j => if h : j=i then 1 else X (⟨j,h⟩ : ChartIndex i)

@[simp] theorem eval_restrictChart {i : Fin 3} (z : ChartVec i) (p : Poly3) :
    eval z (restrictChart i p) = eval (chartIn i z) p := by
  unfold restrictChart
  rw [map_eval₂Hom]
  have hC : (eval z).comp C = RingHom.id ℝ := by
    ext r
    simp
  have hz : (fun j : Fin 3 => eval z (if h : j=i then 1 else X (⟨j,h⟩ : ChartIndex i))) =
      chartIn i z := by
    funext j
    by_cases h : j=i
    · simp only [dif_pos h,map_one,chartIn]
    · simp only [dif_neg h,eval_X,chartIn]
  rw [hC,hz]
  rfl

theorem chart_norm_ge_one (i : Fin 3) (z : ChartVec i) :
    1 ≤ dot (chartIn i z) (chartIn i z) := by
  rw [chart_norm]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (z j))

theorem reference_chart_denominator (i : Fin 3) (z : ChartVec i) :
    1 ≤ eval z (restrictChart i referenceDenominatorPoly) := by
  have hQ := chart_norm_ge_one i z
  have hR : 1 ≤ eval (chartIn i z) polyR := by
    simp only [polyR,map_add,map_pow,eval_polyQ]
    exact (one_le_pow₀ hQ).trans (le_add_of_nonneg_right (sq_nonneg _))
  simp only [eval_restrictChart,referenceDenominatorPoly,map_mul,map_pow,eval_polyQ]
  exact one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hR)

theorem interpolation_chart_denominator (i : Fin 3) (z : ChartVec i) :
    1 ≤ eval z (restrictChart i interpolationDenominatorPoly) := by
  simp only [eval_restrictChart,interpolationDenominatorPoly,map_pow,eval_polyQ]
  exact one_le_pow₀ (chart_norm_ge_one i z)

#print axioms eval_reference_poly
#print axioms eval_interpolation_poly
#print axioms reference_chart_denominator
#print axioms interpolation_chart_denominator

end Qi.RealConstruction
