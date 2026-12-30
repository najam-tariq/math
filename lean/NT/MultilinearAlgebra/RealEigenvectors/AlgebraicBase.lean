import NT.MultilinearAlgebra.RealEigenvectors.ApproximationInput
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.FieldTheory.AlgebraicClosure

open scoped BigOperators Polynomial

namespace Qi.RealConstruction

noncomputable section

/-- The algebraic real numbers, viewed as the actual subfield of ℝ. -/
abbrev algReals : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

abbrev algInclusion : algReals →+* ℝ := algReals.subtype

theorem alg_nat (n : ℕ) : (n:ℝ) ∈ algReals := algReals.natCast_mem n

theorem alg_sqrt {x : ℝ} (hx : x ∈ algReals) : Real.sqrt x ∈ algReals := by
  by_cases h : 0 ≤ x
  · apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt h]
    exact mem_algebraicClosure_iff.mp hx
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h))]
    exact algReals.zero_mem

theorem alg_abs {x : ℝ} (hx : x ∈ algReals) : |x| ∈ algReals := by
  by_cases h : 0 ≤ x
  · simpa only [abs_of_nonneg h] using hx
  · simpa only [abs_of_neg (lt_of_not_ge h)] using algReals.neg_mem hx

theorem alg_dot {a b : R3} (ha : ∀ j, a j ∈ algReals) (hb : ∀ j, b j ∈ algReals) :
    dot a b ∈ algReals :=
  algReals.add_mem (algReals.add_mem (algReals.mul_mem (ha _) (hb _))
    (algReals.mul_mem (ha _) (hb _))) (algReals.mul_mem (ha _) (hb _))

theorem alg_cross {a b : R3} (ha : ∀ j, a j ∈ algReals) (hb : ∀ j, b j ∈ algReals) (j : Fin 3) :
    cross a b j ∈ algReals := by
  fin_cases j
  · change a 1*b 2-a 2*b 1 ∈ algReals
    exact algReals.sub_mem (algReals.mul_mem (ha _) (hb _)) (algReals.mul_mem (ha _) (hb _))
  · change a 2*b 0-a 0*b 2 ∈ algReals
    exact algReals.sub_mem (algReals.mul_mem (ha _) (hb _)) (algReals.mul_mem (ha _) (hb _))
  · change a 0*b 1-a 1*b 0 ∈ algReals
    exact algReals.sub_mem (algReals.mul_mem (ha _) (hb _)) (algReals.mul_mem (ha _) (hb _))

theorem alg_axis (j : Fin 3) : axis j ∈ algReals := by
  have hs : Real.sqrt 14 ∈ algReals := alg_sqrt (by simp)
  fin_cases j
  · exact algReals.div_mem algReals.one_mem hs
  · exact algReals.div_mem (by simp) hs
  · exact algReals.div_mem (by simp) hs

theorem alg_planeAxis (j : Fin 3) : planeAxis j ∈ algReals := by
  have hs : Real.sqrt 5 ∈ algReals := alg_sqrt (by simp)
  fin_cases j
  · exact algReals.div_mem (by simp) hs
  · exact algReals.div_mem (algReals.neg_mem algReals.one_mem) hs
  · exact algReals.zero_mem

theorem alg_coordinate (i j : Fin 3) : coordinate i j ∈ algReals := by
  unfold coordinate
  split
  · exact algReals.one_mem
  · exact algReals.zero_mem

theorem alg_axial (i : Fin 3) : axial i ∈ algReals :=
  alg_dot alg_axis (alg_coordinate i)

theorem alg_radical (i : Fin 3) : radical i ∈ algReals :=
  alg_sqrt (algReals.sub_mem algReals.one_mem (algReals.pow_mem (alg_axial i) 2))

theorem alg_planePoint (i j : Fin 3) : planePoint i j ∈ algReals :=
  algReals.add_mem (algReals.mul_mem (alg_axial i) (alg_axis j))
    (algReals.mul_mem (alg_radical i) (alg_planeAxis j))

theorem alg_perpendicular (i j : Fin 3) : perpendicular i j ∈ algReals := by
  change (radical i)⁻¹ * (coordinate i j-axial i*axis j) ∈ algReals
  exact algReals.mul_mem (algReals.inv_mem (alg_radical i))
    (algReals.sub_mem (alg_coordinate i j) (algReals.mul_mem (alg_axial i) (alg_axis j)))

theorem alg_tangent (i : Fin 3) (b : Fin 2) (j : Fin 3) : tangent i b j ∈ algReals := by
  fin_cases b
  · change radical i*axis j-axial i*planeAxis j ∈ algReals
    exact algReals.sub_mem (algReals.mul_mem (alg_radical i) (alg_axis j))
      (algReals.mul_mem (alg_axial i) (alg_planeAxis j))
  · exact alg_cross alg_axis alg_planeAxis j

theorem alg_halfAngleValue (i : Fin 3) : halfAngleValue i ∈ algReals :=
  algReals.div_mem (alg_dot alg_axis (alg_cross (alg_perpendicular i) alg_planeAxis))
    (algReals.add_mem algReals.one_mem (alg_dot (alg_perpendicular i) alg_planeAxis))

theorem alg_separation (i k : Fin 3) : separation i k ∈ algReals :=
  algReals.sub_mem algReals.one_mem (algReals.pow_mem
    (alg_dot (alg_planePoint k) (alg_planePoint i)) 2)

theorem alg_weight (i : Fin 3) : weights i ∈ algReals :=
  algReals.add_mem (alg_nat i.val) algReals.one_mem

/-- A real polynomial lifted coefficient by coefficient to the algebraic subfield. -/
abbrev algUni : Subring ℝ[X] := (Polynomial.mapRingHom algInclusion).range
abbrev algMv (ι : Type*) : Subring (MvPolynomial ι ℝ) :=
  (MvPolynomial.map (σ := ι) algInclusion).range

theorem algUni_C {c : ℝ} (hc : c ∈ algReals) : Polynomial.C c ∈ algUni := by
  exact ⟨Polynomial.C ⟨c,hc⟩,Polynomial.map_C _⟩

theorem algUni_X : (Polynomial.X : ℝ[X]) ∈ algUni :=
  ⟨Polynomial.X,Polynomial.map_X _⟩

theorem algUni_coeff {p : ℝ[X]} (hp : p ∈ algUni) (k : ℕ) : p.coeff k ∈ algReals := by
  obtain ⟨q,hq⟩ := hp
  rw [← hq,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  exact (q.coeff k).property

theorem algUni_of_coeff {p : ℝ[X]} (hp : ∀ k, p.coeff k ∈ algReals) : p ∈ algUni := by
  apply (Polynomial.mem_map_range algInclusion).mpr
  intro k
  exact ⟨⟨_,hp k⟩,rfl⟩

theorem algMv_coeff {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p ∈ algMv ι) (a : ι →₀ ℕ) :
    p.coeff a ∈ algReals := by
  obtain ⟨q,hq⟩ := hp
  rw [← hq,MvPolynomial.coeff_map]
  exact (q.coeff a).property

theorem algMv_of_coeff {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : ∀ a, p.coeff a ∈ algReals) : p ∈ algMv ι := by
  classical
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  have h := (MvPolynomial.mem_coeffs_iff.mp hc)
  obtain ⟨a,_,rfl⟩ := h
  exact ⟨⟨_,hp a⟩,rfl⟩

theorem algMv_C {ι : Type*} {c : ℝ} (hc : c ∈ algReals) :
    (MvPolynomial.C c : MvPolynomial ι ℝ) ∈ algMv ι :=
  ⟨MvPolynomial.C ⟨c,hc⟩,MvPolynomial.map_C _ _⟩

theorem algMv_X {ι : Type*} (i : ι) : (MvPolynomial.X i : MvPolynomial ι ℝ) ∈ algMv ι :=
  ⟨MvPolynomial.X i,MvPolynomial.map_X _ _⟩

theorem algMv_monomial {ι : Type*} (a : ι →₀ ℕ) {c : ℝ} (hc : c ∈ algReals) :
    MvPolynomial.monomial a c ∈ algMv ι :=
  ⟨MvPolynomial.monomial a ⟨c,hc⟩,MvPolynomial.map_monomial _ _ _⟩

theorem alg_archivedAngle : archivedAngle ∈ algUni := by
  unfold archivedAngle interpolant
  apply algUni.sum_mem
  intro i _
  apply algUni.mul_mem (algUni_C (alg_halfAngleValue i))
  apply algUni.prod_mem
  intro j _
  exact algUni.mul_mem (algUni.sub_mem algUni_X (algUni_C (algReals.pow_mem (alg_axial j) 2)))
    (algUni_C (algReals.inv_mem
      (algReals.sub_mem (algReals.pow_mem (alg_axial i) 2) (algReals.pow_mem (alg_axial j) 2))))

#print axioms alg_planePoint
#print axioms alg_tangent
#print axioms alg_archivedAngle

end

end Qi.RealConstruction
