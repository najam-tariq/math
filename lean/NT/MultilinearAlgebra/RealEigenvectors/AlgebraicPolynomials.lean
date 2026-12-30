import NT.MultilinearAlgebra.RealEigenvectors.AlgebraicBase
import NT.MultilinearAlgebra.RealEigenvectors.Correction

open MvPolynomial
open scoped BigOperators

namespace Qi.RealConstruction

/-- Coefficientwise algebraicity is preserved by polynomial substitution into
any subring containing the images of the algebraic scalars and the variables. -/
theorem algMv_eval₂Hom_mem {ι R : Type*} [CommRing R] (S : Subring R)
    (f : ℝ →+* R) (x : ι → R) {p : MvPolynomial ι ℝ} (hp : p ∈ algMv ι)
    (hf : ∀ c ∈ algReals, f c ∈ S) (hx : ∀ i, x i ∈ S) :
    MvPolynomial.eval₂Hom f x p ∈ S := by
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq]
  apply S.sum_mem
  intro a _
  apply S.mul_mem (hf _ (algMv_coeff hp a))
  apply S.prod_mem
  intro i _
  exact S.pow_mem (hx i) _

theorem algMv_rename {ι τ : Type*} (f : ι → τ) {p : MvPolynomial ι ℝ}
    (hp : p ∈ algMv ι) : rename f p ∈ algMv τ := by
  obtain ⟨q,rfl⟩ := hp
  exact ⟨rename f q,map_rename _ _ _⟩

theorem alg_restrictChart (i : Fin 3) {p : Poly3} (hp : p ∈ algMv (Fin 3)) :
    restrictChart i p ∈ algMv (ChartIndex i) := by
  unfold restrictChart
  apply algMv_eval₂Hom_mem _ _ _ hp (fun _ h => algMv_C h)
  intro j
  by_cases h : j=i
  · simp only [dif_pos h]
    exact (algMv _).one_mem
  · simp only [dif_neg h]
    exact algMv_X _

theorem alg_polyLinear {v : R3} (hv : ∀ i, v i ∈ algReals) :
    polyLinear v ∈ algMv (Fin 3) :=
  (algMv _).add_mem
    ((algMv _).add_mem ((algMv _).mul_mem (algMv_C (hv _)) (algMv_X _))
      ((algMv _).mul_mem (algMv_C (hv _)) (algMv_X _)))
    ((algMv _).mul_mem (algMv_C (hv _)) (algMv_X _))

theorem alg_polyQ : polyQ ∈ algMv (Fin 3) :=
  (algMv _).add_mem
    ((algMv _).add_mem ((algMv _).mul_mem (algMv_X _) (algMv_X _))
      ((algMv _).mul_mem (algMv_X _) (algMv_X _)))
    ((algMv _).mul_mem (algMv_X _) (algMv_X _))

theorem alg_polyP : polyP ∈ algMv (Fin 3) := by
  unfold polyP
  apply (algMv _).sum_mem
  intro k _
  exact (algMv _).mul_mem ((algMv _).mul_mem (algMv_C (algUni_coeff alg_archivedAngle k))
    ((algMv _).pow_mem (alg_polyLinear alg_axis) _)) ((algMv _).pow_mem alg_polyQ _)

theorem alg_polyR : polyR ∈ algMv (Fin 3) :=
  (algMv _).add_mem ((algMv _).pow_mem alg_polyQ _) ((algMv _).pow_mem alg_polyP _)

theorem alg_polyCross {a : R3} (ha : ∀ i, a i ∈ algReals) (j : Fin 3) :
    polyCross a j ∈ algMv (Fin 3) := by
  fin_cases j
  · change C (a 1)*X 2-C (a 2)*X 1 ∈ algMv (Fin 3)
    exact (algMv _).sub_mem ((algMv _).mul_mem (algMv_C (ha _)) (algMv_X _))
      ((algMv _).mul_mem (algMv_C (ha _)) (algMv_X _))
  · change C (a 2)*X 0-C (a 0)*X 2 ∈ algMv (Fin 3)
    exact (algMv _).sub_mem ((algMv _).mul_mem (algMv_C (ha _)) (algMv_X _))
      ((algMv _).mul_mem (algMv_C (ha _)) (algMv_X _))
  · change C (a 0)*X 1-C (a 1)*X 0 ∈ algMv (Fin 3)
    exact (algMv _).sub_mem ((algMv _).mul_mem (algMv_C (ha _)) (algMv_X _))
      ((algMv _).mul_mem (algMv_C (ha _)) (algMv_X _))

theorem alg_polyY (j : Fin 3) : polyY j ∈ algMv (Fin 3) := by
  let S := algMv (Fin 3)
  have h₁ := alg_polyLinear alg_axis
  have h₂ : (C (axis j) : Poly3) ∈ S := algMv_C (alg_axis j)
  have h₃ : (C 2 : Poly3) ∈ S := algMv_C (by simp)
  exact S.sub_mem
    (S.add_mem (S.mul_mem (S.mul_mem alg_polyR h₁) h₂)
      (S.mul_mem (S.sub_mem (S.pow_mem alg_polyQ _) (S.pow_mem alg_polyP _))
        (S.sub_mem (algMv_X _) (S.mul_mem h₁ h₂))))
    (S.mul_mem (S.mul_mem (S.mul_mem h₃ alg_polyP) (S.pow_mem alg_polyQ _))
      (alg_polyCross alg_axis j))

theorem alg_referenceNumeratorPoly : referenceNumeratorPoly ∈ algMv (Fin 3) := by
  unfold referenceNumeratorPoly
  apply (algMv _).sum_mem
  intro j _
  exact (algMv _).mul_mem (algMv_C (alg_weight j)) ((algMv _).pow_mem (alg_polyY j) _)

theorem alg_referenceDenominatorPoly : referenceDenominatorPoly ∈ algMv (Fin 3) :=
  (algMv _).mul_mem alg_polyQ ((algMv _).pow_mem alg_polyR _)

theorem alg_interpolationNumeratorPoly (i : Fin 3) {v : R3} (hv : ∀ j, v j ∈ algReals) :
    interpolationNumeratorPoly i v ∈ algMv (Fin 3) := by
  unfold interpolationNumeratorPoly
  apply (algMv _).mul_mem
    ((algMv _).mul_mem (alg_polyLinear hv) (alg_polyLinear (alg_planePoint i)))
  apply (algMv _).prod_mem
  intro k _
  exact (algMv _).mul_mem ((algMv _).sub_mem alg_polyQ
    ((algMv _).pow_mem (alg_polyLinear (alg_planePoint k)) _))
      (algMv_C (algReals.inv_mem (alg_separation i k)))

theorem alg_interpolationDenominatorPoly : interpolationDenominatorPoly ∈ algMv (Fin 3) :=
  (algMv _).pow_mem alg_polyQ _

theorem alg_coeffBound {ι : Type*} {r : ℝ} (hr : r ∈ algReals)
    {p : MvPolynomial ι ℝ} (hp : p ∈ algMv ι) : coeffBound r p ∈ algReals := by
  unfold coeffBound
  apply algReals.sum_mem
  intro a _
  exact algReals.mul_mem (alg_abs (algMv_coeff hp a)) (algReals.pow_mem hr (a.degree : ℕ))

theorem alg_chartTrunc {ι : Type*} {U V : MvPolynomial ι ℝ} (hU : U ∈ algMv ι)
    (hV : V ∈ algMv ι) (m : ℕ) : chartTrunc U V m ∈ algMv ι := by
  have hM : majorant V ∈ algReals :=
    algReals.add_mem algReals.one_mem (alg_coeffBound (by simp) hV)
  have hC : (C (majorant V)⁻¹ : MvPolynomial ι ℝ) ∈ algMv ι :=
    algMv_C (algReals.inv_mem hM)
  unfold chartTrunc
  apply (algMv _).mul_mem ((algMv _).mul_mem hU hC)
  apply (algMv _).sum_mem
  intro k _
  exact (algMv _).pow_mem ((algMv _).sub_mem (algMv _).one_mem ((algMv _).mul_mem hV hC)) _

theorem alg_chartLift {i : Fin 3} (m : ℕ) {p : ChartPolynomial i}
    (hp : p ∈ algMv (ChartIndex i)) : chartLift m p ∈ algMv (Fin 3) := by
  unfold chartLift
  apply (algMv _).sum_mem
  intro s _
  exact (algMv _).mul_mem ((algMv _).pow_mem (algMv_X _) _)
    (algMv_rename _ (algMv_monomial _ (algMv_coeff hp s)))

theorem alg_approximationNumerator {U V : (i : Fin 3) → ChartPolynomial i}
    (hU : ∀ i, U i ∈ algMv (ChartIndex i)) (hV : ∀ i, V i ∈ algMv (ChartIndex i))
    (m : ℕ) : approximationNumerator U V m ∈ algMv (Fin 3) := by
  unfold approximationNumerator
  apply (algMv _).sum_mem
  intro i _
  exact alg_chartLift m (alg_chartTrunc (hU i) (hV i) m)

theorem alg_referenceNumerator (m : ℕ) : referenceNumerator m ∈ algMv (Fin 3) :=
  alg_approximationNumerator (fun i => alg_restrictChart i alg_referenceNumeratorPoly)
    (fun i => alg_restrictChart i alg_referenceDenominatorPoly) m

theorem alg_correctionNumerator (a : JetIndex) (m : ℕ) : correctionNumerator a m ∈ algMv (Fin 3) :=
  alg_approximationNumerator
    (fun i => alg_restrictChart i (alg_interpolationNumeratorPoly a.1 (alg_tangent a.1 a.2)))
    (fun i => alg_restrictChart i alg_interpolationDenominatorPoly) m

#print axioms alg_referenceNumerator
#print axioms alg_correctionNumerator

end Qi.RealConstruction
