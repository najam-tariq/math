import NT.QuantumInformation.LocalRanks.SpecialUnitaryHeatEntropy
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.NormedSpace

open Finset Matrix NormedSpace MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "G" => MatSU J
local notation "nuSU" => specialUnitaryHaar J

/-- A polynomial of degree at most `n`, represented as a sum of diagonal
values of continuous multilinear coefficient forms. The coefficients need
not be symmetric. This is a finite-dimensional space before any quotient. -/
abbrev SUPolynomialCoeffs (J : Type*) [Fintype J] (n : ℕ) :=
  (k : Fin (n + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin k.val => Matrix J J ℂ) ℝ

local notation "C" => SUPolynomialCoeffs J
local notation "CF" k => ContinuousMultilinearMap ℝ (fun _ : Fin k => M) ℝ

private instance finiteCoeffForm (k : ℕ) : Module.Finite ℝ (CF k) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear) (fun _ _ h =>
    ContinuousMultilinearMap.ext fun v => congrFun (congrArg DFunLike.coe h) v)

omit [DecidableEq J] in
theorem suPolynomialCoeffs_moduleFinite (n : ℕ) : Module.Finite ℝ (C n) := inferInstance

/-- Evaluation of the polynomial given by these coefficients. -/
def suPolynomialEval {n : ℕ} (c : C n) (A : M) : ℝ := ∑ k, c k (fun _ => A)

private def constTuple (k : ℕ) : M →L[ℝ] (Fin k → M) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ M

theorem suPolynomialEval_contDiff {n : ℕ} (c : C n) : ContDiff ℝ ∞ (suPolynomialEval c) := by
  unfold suPolynomialEval
  apply ContDiff.sum
  intro k _
  change ContDiff ℝ ∞ (⇑(c k) ∘ constTuple (J := J) k.val)
  exact (c k).contDiff.comp (constTuple (J := J) k.val).contDiff

private def suCoeffDerivePart (X : S) (k : ℕ) : (CF k) →L[ℝ] (CF k) :=
  ∑ i : Fin k, ContinuousMultilinearMap.compContinuousLinearMapL
    (fun j : Fin k => if j = i then suLeftVector X else ContinuousLinearMap.id ℝ M)

/-- Lift the left-invariant derivative to polynomial coefficients, preserving
each degree separately by replacing one multilinear input at a time. -/
def suCoeffDerive (X : S) (n : ℕ) : C n →L[ℝ] C n :=
  ContinuousLinearMap.pi fun k => (suCoeffDerivePart X k.val).comp (ContinuousLinearMap.proj k)

private theorem suCoeffDerivePart_eval (X : S) {k : ℕ} (c : CF k) (A : M) :
    suDerive X (fun A => c (fun _ => A)) A = (suCoeffDerivePart X k c) (fun _ => A) := by
  let d := constTuple (J := J) k
  have h : HasFDerivAt (fun A => c (fun _ => A)) ((c.linearDeriv (d A)).comp d) A :=
    (c.hasFDerivAt (d A)).comp A d.hasFDerivAt
  unfold suDerive suCoeffDerivePart
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    ContinuousLinearMap.sum_apply, ContinuousMultilinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  change c (Function.update (fun _ => A) i _) =
    c (fun j => (if j = i then suLeftVector X else ContinuousLinearMap.id ℝ M) A)
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    simp [d, constTuple]
  · simp [hji]

theorem suCoeffDerive_intertwines (X : S) {n : ℕ} (c : C n) :
    suDerive X (suPolynomialEval c) = suPolynomialEval (suCoeffDerive X n c) := by
  funext A
  unfold suPolynomialEval
  rw [suDerive_finsetSum X _ (f := fun k A => c k (fun _ => A))
    (fun k _ => ((c k).contDiff.comp (constTuple k.val).contDiff (n := ∞)).differentiable (by simp)) A]
  exact sum_congr rfl fun k _ => suCoeffDerivePart_eval X (c k) A

/-- The exact finite coefficient operator for the sum of squares. -/
def suCoeffLaplace (E : ι → S) (n : ℕ) : C n →L[ℝ] C n :=
  ∑ i, (suCoeffDerive (E i) n).comp (suCoeffDerive (E i) n)

/-- Evaluating the finite operator gives the actual generator, with no projection
onto an approximate subspace of observables. -/
theorem suCoeffLaplace_intertwines (E : ι → S) {n : ℕ} (c : C n) :
    suLaplace E (suPolynomialEval c) = suPolynomialEval (suCoeffLaplace E n c) := by
  funext A
  unfold suLaplace
  simp_rw [suCoeffDerive_intertwines]
  simp only [suPolynomialEval, suCoeffLaplace, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, Finset.sum_apply, ContinuousMultilinearMap.sum_apply]
  exact Finset.sum_comm

private def suPolynomialEvalAt {n : ℕ} (A : M) : C n →L[ℝ] ℝ :=
  ({ toFun := fun c => suPolynomialEval c A
     map_add' := by intro c d; simp [suPolynomialEval, Finset.sum_add_distrib]
     map_smul' := by intro r c; simp [suPolynomialEval, Finset.mul_sum] } : C n →ₗ[ℝ] ℝ).toContinuousLinearMap

private abbrev SUCoeffCoordinateSpace (J : Type*) [Fintype J] (n : ℕ) :=
  Fin (Module.finrank ℝ (SUPolynomialCoeffs J n)) → ℝ

local notation "V" => SUCoeffCoordinateSpace J

private def suCoeffCoordinates (n : ℕ) : C n ≃ₗ[ℝ] (V n) :=
  (Module.finBasis ℝ (C n)).equivFun

private def suCoeffLaplaceCoordinates (E : ι → S) (n : ℕ) : (V n) →L[ℝ] (V n) :=
  LinearMap.toContinuousLinearMap ((suCoeffCoordinates (J := J) n).conj
    (suCoeffLaplace E n).toLinearMap : (V n) →ₗ[ℝ] (V n))

private theorem suCoeffLaplaceCoordinates_decode (E : ι → S) (n : ℕ) (x : V n) :
    (suCoeffCoordinates (J := J) n).symm (suCoeffLaplaceCoordinates E n x) =
      suCoeffLaplace E n ((suCoeffCoordinates (J := J) n).symm x) := by
  change (suCoeffCoordinates (J := J) n).symm
    ((suCoeffCoordinates (J := J) n).conj (suCoeffLaplace E n).toLinearMap x) = _
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

def suPolynomialHeatCoeffs (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) : C n :=
  (suCoeffCoordinates (J := J) n).symm
    ((exp (t • suCoeffLaplaceCoordinates E n)) (suCoeffCoordinates (J := J) n c))

/-- A real-time solution of the actual matrix diffusion on polynomial data.
The exponential is taken in finite coordinates of the polynomial space. -/
def suPolynomialHeat (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) : M → ℝ :=
  suPolynomialEval (suPolynomialHeatCoeffs E c t)

@[simp] theorem suPolynomialHeat_zero (E : ι → S) {n : ℕ} (c : C n) :
    suPolynomialHeat E c 0 = suPolynomialEval c := by
  simp [suPolynomialHeat, suPolynomialHeatCoeffs]

/-- The actual heat equation holds pointwise at every time, including on the
literal determinant-one group. This statement alone does not assert mixing. -/
theorem suPolynomialHeat_hasDerivAt (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) (A : M) :
    HasDerivAt (fun s => suPolynomialHeat E c s A) (suLaplace E (suPolynomialHeat E c t) A) t := by
  let L := suCoeffLaplaceCoordinates E n
  let c₀ := suCoeffCoordinates (J := J) n c
  let e := ((suCoeffCoordinates (J := J) n).symm.toLinearMap).toContinuousLinearMap
  let T := ((suPolynomialEvalAt A).comp e).comp (ContinuousLinearMap.apply ℝ (V n) c₀)
  have h := T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' L t)
  change HasDerivAt (fun s => suPolynomialHeat E c s A)
    (suPolynomialEval ((suCoeffCoordinates (J := J) n).symm (L ((exp (t • L)) c₀))) A) t at h
  rw [suCoeffLaplaceCoordinates_decode] at h
  rw [suPolynomialHeat, suCoeffLaplace_intertwines]
  exact h

/-- Differentiating a spatial derivative of the actual polynomial solution
in time agrees with taking the spatial derivative of the generator. -/
theorem suPolynomialHeat_derive_hasDerivAt (E : ι → S) {n : ℕ} (c : C n) (X : S) (t : ℝ) (A : M) :
    HasDerivAt (fun s => suDerive X (suPolynomialHeat E c s) A)
      (suDerive X (suLaplace E (suPolynomialHeat E c t)) A) t := by
  let L := suCoeffLaplaceCoordinates E n
  let c₀ := suCoeffCoordinates (J := J) n c
  let e := ((suCoeffCoordinates (J := J) n).symm.toLinearMap).toContinuousLinearMap
  let T := (((suPolynomialEvalAt A).comp (suCoeffDerive X n)).comp e).comp
    (ContinuousLinearMap.apply ℝ (V n) c₀)
  have h := T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' L t)
  change HasDerivAt (fun s => suPolynomialEval (suCoeffDerive X n (suPolynomialHeatCoeffs E c s)) A)
    (suPolynomialEval (suCoeffDerive X n
      ((suCoeffCoordinates (J := J) n).symm (L ((exp (t • L)) c₀)))) A) t at h
  rw [suCoeffLaplaceCoordinates_decode] at h
  simp_rw [suPolynomialHeat, suCoeffLaplace_intertwines, suCoeffDerive_intertwines]
  exact h

theorem suPolynomialHeat_contDiff (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) :
    ContDiff ℝ ∞ (suPolynomialHeat E c t) := suPolynomialEval_contDiff _

private theorem suPolynomialEval_continuous {n : ℕ} :
    Continuous (fun p : C n × M => suPolynomialEval p.1 p.2) := by
  unfold suPolynomialEval
  apply continuous_finset_sum
  intro k _
  exact ((continuous_apply k).comp continuous_fst).eval
    ((constTuple (J := J) k.val).continuous.comp continuous_snd)

private theorem suPolynomialHeatCoeffs_continuous (E : ι → S) {n : ℕ} (c : C n) :
    Continuous (suPolynomialHeatCoeffs E c) := by
  let L := suCoeffLaplaceCoordinates E n
  have ht : Continuous (fun t : ℝ => exp (t • L)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' L t).continuousAt
  exact ((suCoeffCoordinates (J := J) n).symm.toLinearMap.continuous_of_finiteDimensional).comp
    (ht.eval_const (suCoeffCoordinates (J := J) n c))

theorem suPolynomialHeat_continuous_joint (E : ι → S) {n : ℕ} (c : C n) :
    Continuous (fun p : ℝ × M => suPolynomialHeat E c p.1 p.2) :=
  suPolynomialEval_continuous.comp
    (((suPolynomialHeatCoeffs_continuous E c).comp continuous_fst).prodMk continuous_snd)

theorem suPolynomialHeat_generator_continuous_joint (E : ι → S) {n : ℕ} (c : C n) :
    Continuous (fun p : ℝ × M => suLaplace E (suPolynomialHeat E c p.1) p.2) := by
  simp_rw [suPolynomialHeat, suCoeffLaplace_intertwines]
  exact suPolynomialEval_continuous.comp
    (((suCoeffLaplace E n).continuous.comp ((suPolynomialHeatCoeffs_continuous E c).comp
      continuous_fst)).prodMk continuous_snd)

theorem suPolynomialHeat_derive_continuous_joint (E : ι → S) {n : ℕ} (c : C n) (X : S) :
    Continuous (fun p : ℝ × M => suDerive X (suPolynomialHeat E c p.1) p.2) := by
  simp_rw [suPolynomialHeat, suCoeffDerive_intertwines]
  exact suPolynomialEval_continuous.comp
    (((suCoeffDerive X n).continuous.comp ((suPolynomialHeatCoeffs_continuous E c).comp
      continuous_fst)).prodMk continuous_snd)

theorem suPolynomialHeat_generator_derive_continuous_joint (E : ι → S) {n : ℕ} (c : C n) (X : S) :
    Continuous (fun p : ℝ × M => suDerive X (suLaplace E (suPolynomialHeat E c p.1)) p.2) := by
  simp_rw [suPolynomialHeat, suCoeffLaplace_intertwines, suCoeffDerive_intertwines]
  exact suPolynomialEval_continuous.comp
    ((((suCoeffDerive X n).continuous.comp (suCoeffLaplace E n).continuous).comp
      ((suPolynomialHeatCoeffs_continuous E c).comp continuous_fst)).prodMk continuous_snd)

attribute [local irreducible] suPolynomialHeat

set_option maxHeartbeats 400000 in
/-- The constructed polynomial heat solution preserves its normalized Haar mean at all times. -/
theorem suPolynomialHeat_mass (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) :
    (∫ U : G, suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) ∂nuSU) =
      ∫ U : G, suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U) ∂nuSU := by
  let F (s : ℝ) (U : G) := suPolynomialHeat (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)
  let H (s : ℝ) (U : G) := suLaplace E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c s) (specialUnitaryMatrix (J := J) U)
  have hc : Continuous (Function.uncurry F) := (suPolynomialHeat_continuous_joint (J := J) (ι := ι) (n := n) E c).comp
    (continuous_fst.prodMk ((specialUnitaryMatrix_continuous (J := J)).comp continuous_snd))
  have hd : Continuous (Function.uncurry H) := (suPolynomialHeat_generator_continuous_joint (J := J) (ι := ι) (n := n) E c).comp
    (continuous_fst.prodMk ((specialUnitaryMatrix_continuous (J := J)).comp continuous_snd))
  have hv0 (s : ℝ) : (∫ U : G, H s U ∂nuSU) = 0 :=
    suLaplace_integral_zero (J := J) (ι := ι) E (suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) E c s)
  have r : (∫ U : G, F t U ∂nuSU) = ∫ U : G, F 0 U ∂nuSU :=
    suIntegral_mass_constant (J := J) (u := F) (v := H) hc hd
      (fun s U => suPolynomialHeat_hasDerivAt (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)) hv0 t
  change (∫ U : G, suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) ∂nuSU) =
    ∫ U : G, suPolynomialHeat (J := J) (ι := ι) (n := n) E c 0 (specialUnitaryMatrix (J := J) U) ∂nuSU at r
  rw [suPolynomialHeat_zero] at r
  exact r

set_option maxHeartbeats 400000 in
/-- Entropy production of the constructed polynomial solution on any time
slab on which the density is positive on the determinant-one group. -/
theorem suPolynomialHeat_entropy (E : ι → S) {n : ℕ} (c : C n) {a b t : ℝ}
    (ha : a < t) (hb : t < b)
    (hp : ∀ s ∈ Set.Icc a b, ∀ U : G, 0 < suPolynomialHeat (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)) :
    HasDerivAt (fun s => testEntropy nuSU (fun U : G => suPolynomialHeat (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)))
      (-(∫ U : G, suEnergy E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t) (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t) (specialUnitaryMatrix (J := J) U) /
        suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) ∂nuSU)) t := by
  let u (s : ℝ) (U : G) := suPolynomialHeat (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)
  let v (s : ℝ) (U : G) := suLaplace E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c s) (specialUnitaryMatrix (J := J) U)
  have hu : Continuous (Function.uncurry u) := (suPolynomialHeat_continuous_joint (J := J) (ι := ι) (n := n) E c).comp
    (continuous_fst.prodMk ((specialUnitaryMatrix_continuous (J := J)).comp continuous_snd))
  have hv : Continuous (Function.uncurry v) := (suPolynomialHeat_generator_continuous_joint (J := J) (ι := ι) (n := n) E c).comp
    (continuous_fst.prodMk ((specialUnitaryMatrix_continuous (J := J)).comp continuous_snd))
  exact suHeat_entropy_hasDerivAt (J := J) (ι := ι) E (u := u) (v := v) (f := suPolynomialHeat (J := J) (ι := ι) (n := n) E c t)
    ha hb hu.continuousOn hv.continuousOn
    (fun s _ U => suPolynomialHeat_hasDerivAt (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)) hp
    (suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) E c t) rfl rfl

#print axioms suPolynomialCoeffs_moduleFinite
#print axioms suCoeffLaplace_intertwines
#print axioms suPolynomialHeat_hasDerivAt
#print axioms suPolynomialHeat_derive_hasDerivAt
#print axioms suPolynomialHeat_mass
#print axioms suPolynomialHeat_entropy

end
end SeparableVolume
