import NT.MultilinearAlgebra.RealEigenvectors.Conclusion
import NT.MultilinearAlgebra.RealEigenvectors.AlgebraicPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MvPolynomial Matrix
open scoped BigOperators Polynomial

namespace Qi.RealConstruction

private noncomputable def fermatPoly (m : ℕ) : Poly3 :=
  ∑ i : Fin 3, X i^m

@[simp] private theorem fermatPoly_eval (m : ℕ) (x : R3) :
    eval x (fermatPoly m)=approximationDenominator m x := by
  simp [fermatPoly,approximationDenominator]

private theorem alg_fermatPoly (m : ℕ) : fermatPoly m ∈ algMv (Fin 3) := by
  unfold fermatPoly
  exact (algMv _).sum_mem fun i _ => (algMv _).pow_mem (algMv_X i) _

/-- The exact univariate restriction to an affine line; its constant and
linear coefficients control the value and first derivative at its origin. -/
private noncomputable def affineRestriction (p : Poly3) (x v : R3) : ℝ[X] :=
  eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i)+Polynomial.X*Polynomial.C (v i)) p

private theorem affineRestriction_eval (p : Poly3) (x v : R3) (t : ℝ) :
    (affineRestriction p x v).eval t=eval (x+t • v) p := by
  change Polynomial.evalRingHom t (eval₂Hom Polynomial.C _ p)=_
  rw [map_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  rw [hC]
  have hvars : (fun i : Fin 3 =>
      Polynomial.evalRingHom t (Polynomial.C (x i)+Polynomial.X*Polynomial.C (v i))) =
      x+t • v := by
    funext i
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  rw [hvars]
  rfl

private theorem alg_affineRestriction {p : Poly3} (hp : p ∈ algMv (Fin 3)) {x v : R3}
    (hx : ∀ i, x i ∈ algReals) (hv : ∀ i, v i ∈ algReals) :
    affineRestriction p x v ∈ algUni :=
  algMv_eval₂Hom_mem algUni Polynomial.C _ hp (fun _ h => algUni_C h) fun i =>
    algUni.add_mem (algUni_C (hx i)) (algUni.mul_mem algUni_X (algUni_C (hv i)))

private theorem algUni_origin {p : ℝ[X]} (hp : p ∈ algUni) :
    p.eval 0 ∈ algReals ∧ p.derivative.eval 0 ∈ algReals := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative]
  simpa using And.intro (algUni_coeff hp 0) (algUni_coeff hp 1)

private theorem alg_fermat_derivative {p : Poly3} (hp : p ∈ algMv (Fin 3))
    {m : ℕ} (hm : Even m) {x v : R3} (hx : x ≠ 0)
    (hxa : ∀ i, x i ∈ algReals) (hva : ∀ i, v i ∈ algReals) :
    deriv (fun t : ℝ => eval (x+t • v) p/approximationDenominator m (x+t • v)) 0 ∈ algReals := by
  let u := affineRestriction p x v
  let d := affineRestriction (fermatPoly m) x v
  have hu : u.eval 0 ∈ algReals ∧ u.derivative.eval 0 ∈ algReals :=
    algUni_origin (alg_affineRestriction hp hxa hva)
  have hd : d.eval 0 ∈ algReals ∧ d.derivative.eval 0 ∈ algReals :=
    algUni_origin (alg_affineRestriction (alg_fermatPoly m) hxa hva)
  have hdn : d.eval 0 ≠ 0 := by
    change (affineRestriction (fermatPoly m) x v).eval 0 ≠ 0
    rw [affineRestriction_eval,fermatPoly_eval,zero_smul,add_zero]
    exact (approximationDenominator_pos hm hx).ne'
  have he :
      (fun t : ℝ => eval (x+t • v) p/approximationDenominator m (x+t • v)) =
      fun t => u.eval t/d.eval t := by
    funext t
    simp [u,d,affineRestriction_eval]
  have hder : HasDerivAt (fun t : ℝ => u.eval t/d.eval t)
      ((u.derivative.eval 0*d.eval 0-u.eval 0*d.derivative.eval 0)/(d.eval 0)^2) 0 :=
    (u.hasDerivAt 0).div (d.hasDerivAt 0) hdn
  rw [he,hder.deriv]
  exact algReals.div_mem (algReals.sub_mem (algReals.mul_mem hu.2 hd.1)
    (algReals.mul_mem hu.1 hd.2)) (algReals.pow_mem hd.1 (2 : ℕ))

private theorem alg_jet_of_numerator {p : Poly3} (hp : p ∈ algMv (Fin 3))
    {m : ℕ} (hm : Even m) (a : JetIndex) :
    jets (fun x => eval x p/approximationDenominator m x) a ∈ algReals := by
  change deriv (fun t : ℝ => eval (planePoint a.1+t • tangent a.1 a.2) p /
    approximationDenominator m (planePoint a.1+t • tangent a.1 a.2)) 0 ∈ algReals
  exact alg_fermat_derivative hp hm (planePoint_ne_zero a.1)
    (alg_planePoint a.1) (alg_tangent a.1 a.2)

theorem alg_referenceJet {m : ℕ} (hm : Even m) (a : JetIndex) :
    jets (referenceApproximation m) a ∈ algReals :=
  alg_jet_of_numerator (alg_referenceNumerator m) hm a

theorem alg_jetMatrix {m : ℕ} (hm : Even m) (a b : JetIndex) :
    jetMatrix m a b ∈ algReals :=
  alg_jet_of_numerator (alg_correctionNumerator b m) hm a

private theorem alg_matrix_divisor {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : ∀ i j, A i j ∈ algReals) (i j : n) :
    A.det ∈ algReals ∧ A.adjugate i j ∈ algReals := by
  let B : Matrix n n algReals := Matrix.of fun p q => ⟨A p q,hA p q⟩
  have hB : algInclusion.mapMatrix B=A := by
    ext
    rfl
  constructor
  · rw [← hB,← RingHom.map_det]
    exact B.det.property
  · rw [← hB,← RingHom.map_adjugate]
    exact (B.adjugate i j).property

private theorem alg_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : ∀ i j, A i j ∈ algReals) (i j : n) :
    (A⁻¹) i j ∈ algReals := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  have h := alg_matrix_divisor A hA i j
  exact algReals.mul_mem (algReals.inv_mem h.1) h.2

theorem alg_jetCorrection {m : ℕ} (hm : Even m) (a : JetIndex) :
    jetCorrection m a ∈ algReals := by
  change (∑ b : JetIndex, ((jetMatrix m)⁻¹) a b * jets (referenceApproximation m) b) ∈ algReals
  exact algReals.sum_mem fun b _ =>
    algReals.mul_mem (alg_matrix_inv _ (alg_jetMatrix hm) a b) (alg_referenceJet hm b)

theorem alg_correctedNumerator {m : ℕ} (hm : Even m) :
    correctedNumerator m ∈ algMv (Fin 3) := by
  unfold correctedNumerator
  apply (algMv _).sub_mem (alg_referenceNumerator m)
  apply (algMv _).sum_mem
  intro a _
  exact (algMv _).mul_mem (algMv_C (alg_jetCorrection hm a)) (alg_correctionNumerator a m)

/-- Every entry of the actual archived tensor is algebraic over ℚ
at every even order, including all sufficiently large witness orders. -/
theorem archivedTensor_algebraic {k : ℕ} (hm : Even (k+1)) (j : Fin (k+1) → Fin 3) :
    IsAlgebraic ℚ (archivedTensor k j) := by
  apply mem_algebraicClosure_iff.mp
  exact algReals.div_mem (algMv_coeff (alg_correctedNumerator hm) (Qi.monomialIndex j))
    (alg_nat (Qi.fibre (m := k+1) (Qi.monomialIndex j)).card)

/-- The full manuscript witness: an eventually exact family of real
supersymmetric even-order tensors with algebraic entries and exactly the
three prescribed H-eigenvector lines. -/
theorem archivedTensor_algebraic_exact_eigenvectors :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k+1 → Even (k+1) →
      Qi.Supersymmetric (archivedTensor k) ∧
      (∀ j, IsAlgebraic ℚ (archivedTensor k j)) ∧
      ∀ x : R3, Qi.Eigenvector ℝ (archivedTensor k) x ↔
        ∃ i : Fin 3, ∃ c : ℝ, c ≠ 0 ∧ x=c • planePoint i := by
  obtain ⟨N,hN⟩ := archivedTensor_exact_eigenvectors
  exact ⟨N,fun k hk he => ⟨archivedTensor_symmetric k,archivedTensor_algebraic he,hN k hk he⟩⟩

#print axioms alg_jetCorrection
#print axioms archivedTensor_algebraic
#print axioms archivedTensor_algebraic_exact_eigenvectors

end Qi.RealConstruction
