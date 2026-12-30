import NT.QuantumInformation.LocalRanks.SpecialUnitaryFisherDecay
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Algebra.Module.Projective

open BoundedContinuousFunction Finset Matrix MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "M" => Matrix J J ℂ
local notation "S" => specialUnitaryAlgebra J
local notation "G" => MatSU J
local notation "C" => SUPolynomialCoeffs J
local notation "B" => G →ᵇ ℝ
local notation "nuSU" => specialUnitaryHaar J

/-- Normalized Haar mean is continuous for the uniform norm. -/
def suMean : B →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ U, f U ∂nuSU
      map_add' := fun f g => integral_add (f.integrable nuSU) (g.integrable nuSU)
      map_smul' := fun r f => by
        change (∫ U, r * f U ∂nuSU) = r * ∫ U, f U ∂nuSU
        exact integral_const_mul r _ }
    1 (fun f => by simpa only [one_mul] using f.norm_integral_le_norm nuSU)

@[simp] theorem suMean_apply (f : B) : suMean f = ∫ U, f U ∂nuSU := rfl

private def suConstLinear : ℝ →ₗ[ℝ] B where
  toFun := BoundedContinuousFunction.const G
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] private theorem suMean_const (a : ℝ) : suMean (BoundedContinuousFunction.const G a) = a := by
  simp [suMean_apply]

/-- The polynomial observable, first evaluated and then restricted to the
actual compact group, with its uniform norm. -/
def suPolynomialRestriction (n : ℕ) : C n →ₗ[ℝ] B where
  toFun c := BoundedContinuousFunction.mkOfCompact
    ⟨(suPolynomialEval c) ∘ specialUnitaryMatrix,
      (suPolynomialEval_contDiff c).continuous.comp specialUnitaryMatrix_continuous⟩
  map_add' c d := by
    ext U
    change suPolynomialEval (c+d) (specialUnitaryMatrix U) = _
    simp [suPolynomialEval, Finset.sum_add_distrib]
  map_smul' r c := by
    ext U
    change suPolynomialEval (r • c) (specialUnitaryMatrix U) = _
    simp [suPolynomialEval, Finset.mul_sum]

@[simp] theorem suPolynomialRestriction_apply {n : ℕ} (c : C n) (U : G) :
    suPolynomialRestriction n c U = suPolynomialEval c (specialUnitaryMatrix U) := rfl

/-- Center a polynomial restriction by its normalized Haar mean. -/
def suPolynomialCentered (n : ℕ) : C n →ₗ[ℝ] B :=
  (suPolynomialRestriction n) - suConstLinear.comp (suMean.toLinearMap.comp (suPolynomialRestriction n))

@[simp] theorem suPolynomialCentered_apply {n : ℕ} (c : C n) (U : G) :
    suPolynomialCentered n c U = suPolynomialEval c (specialUnitaryMatrix U) -
      suMean (suPolynomialRestriction n c) := rfl

/-- The space of actual centered restrictions, with redundant coefficients removed. -/
abbrev suCenteredSpace (J : Type*) [Fintype J] [DecidableEq J] (n : ℕ) : Submodule ℝ ((MatSU J) →ᵇ ℝ) :=
  LinearMap.range (suPolynomialCentered (J := J) n)

local notation "V" => suCenteredSpace J

instance suCenteredSpace_finite (n : ℕ) : Module.Finite ℝ (V n) := by
  letI := suPolynomialCoeffs_moduleFinite (J := J) n
  unfold suCenteredSpace
  infer_instance

private theorem suCentered_exists_lift (n : ℕ) :
    ∃ l : (V n) →ₗ[ℝ] C n, (suPolynomialCentered (J := J) n).rangeRestrict.comp l = .id := by
  let f : C n →ₗ[ℝ] (V n) := (suPolynomialCentered (J := J) n).rangeRestrict
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp
    (suPolynomialCentered (J := J) n).range_rangeRestrict
  let b := Module.Basis.ofVectorSpace ℝ (V n)
  let l : (V n) →ₗ[ℝ] C n := b.constr ℝ (fun i => Classical.choose (hf (b i)))
  refine ⟨l,b.ext ?_⟩
  intro i
  change f (l (b i)) = b i
  dsimp only [l]
  rw [Module.Basis.constr_basis]
  exact Classical.choose_spec (hf (b i))

/-- A coefficient realization of a centered observable; subsequent
identities show all directional evaluations are independent of this choice. -/
def suCenteredLift (n : ℕ) : (V n) →ₗ[ℝ] C n :=
  Classical.choose (suCentered_exists_lift (J := J) n)

theorem suCentered_lift_restrict {n : ℕ} (z : V n) :
    suPolynomialCentered n (suCenteredLift n z) = (z : B) := by
  have h := Classical.choose_spec (suCentered_exists_lift (J := J) n)
  exact congrArg (fun f : (V n) →ₗ[ℝ] (V n) => (f z : B)) h

@[simp] theorem suCentered_mean_zero {n : ℕ} (z : V n) : suMean (z : B) = 0 := by
  rw [← suCentered_lift_restrict z]
  change suMean ((suPolynomialRestriction n (suCenteredLift n z)) -
    BoundedContinuousFunction.const G (suMean (suPolynomialRestriction n (suCenteredLift n z)))) = 0
  rw [map_sub, suMean_const, sub_self]

/-- The coefficient action descends to the actual centered restrictions. -/
def suCenteredDirection (X : S) (n : ℕ) : (V n) →ₗ[ℝ] B :=
  (suPolynomialRestriction n).comp ((suCoeffDerive X n).toLinearMap.comp (suCenteredLift n))

private theorem suPolynomialCentered_hasSUDeriv (X : S) {n : ℕ} (c : C n) :
    HasSUDeriv X (suPolynomialCentered n c) (suPolynomialRestriction n (suCoeffDerive X n c)) := by
  have hf := (contDiff_infty_iff_fderiv.mp (suPolynomialEval_contDiff c)).1
  have h := suDerive_hasSUDeriv X hf
  intro U
  have he := (h U).sub (hasDerivAt_const (0 : ℝ) (suMean (suPolynomialRestriction n c)))
  rw [sub_zero] at he
  simpa only [Function.comp_apply, suPolynomialCentered_apply, suPolynomialRestriction_apply,
    suCoeffDerive_intertwines] using he

theorem suCenteredDirection_hasSUDeriv (X : S) {n : ℕ} (z : V n) :
    HasSUDeriv X (z : B) (suCenteredDirection X n z) := by
  have he := suPolynomialCentered_hasSUDeriv X (suCenteredLift n z)
  rw [suCentered_lift_restrict] at he
  exact he

theorem suCenteredDirection_eq_of_restrict (X : S) {n : ℕ} (z : V n) (c : C n)
    (hz : (z : B) = suPolynomialCentered n c) (U : G) :
    suCenteredDirection X n z U = suDerive X (suPolynomialEval c) (specialUnitaryMatrix U) := by
  have hd := suCenteredDirection_hasSUDeriv X z
  rw [hz] at hd
  have he := (hd U).unique (suPolynomialCentered_hasSUDeriv X c U)
  simpa only [suPolynomialRestriction_apply, suCoeffDerive_intertwines] using he

/-- The quadratic energy on the finite-dimensional range, measured with
exactly the archived Haar probability. -/
def suCenteredEnergy (E : ι → S) (n : ℕ) (z : V n) : ℝ :=
  suMean (∑ i, (suCenteredDirection (E i) n z)^2)

set_option maxHeartbeats 500000 in
theorem suCenteredEnergy_continuous (E : ι → S) (n : ℕ) :
    Continuous (suCenteredEnergy E n) := by
  have hd (i : ι) : Continuous (fun z : V n => suCenteredDirection (J := J) (E i) n z) := by
    let L : (V n) →ₗ[ℝ] B := suCenteredDirection (J := J) (E i) n
    have h : Continuous (L : (V n) → B) :=
      @LinearMap.continuous_of_finiteDimensional ℝ _ (V n) _ _ _ _ _ B _ _ _ _ _ _ _ _ L
    exact h
  have hsum : Continuous (fun z : V n => ∑ i, (suCenteredDirection (J := J) (E i) n z)^2) :=
    continuous_finset_sum _ fun i _ => (hd i).pow 2
  exact (suMean (J := J)).continuous.comp hsum

theorem suCenteredEnergy_nonneg (E : ι → S) {n : ℕ} (z : V n) : 0 ≤ suCenteredEnergy E n z := by
  apply integral_nonneg
  intro U
  simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.pow_apply]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem suCenteredEnergy_eq_integral (E : ι → S) {n : ℕ} (z : V n) (c : C n)
    (hz : (z : B) = suPolynomialCentered n c) :
    suCenteredEnergy E n z =
      ∫ U : G, suEnergy E (suPolynomialEval c) (suPolynomialEval c) (specialUnitaryMatrix U) ∂nuSU := by
  unfold suCenteredEnergy
  rw [suMean_apply]
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.pow_apply, suEnergy]
  exact sum_congr rfl (fun i _ => by rw [suCenteredDirection_eq_of_restrict (E i) z c hz U, pow_two])

#print axioms suCenteredDirection_eq_of_restrict
#print axioms suCenteredEnergy_eq_integral

end
end SeparableVolume
