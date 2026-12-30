import NT.QuantumInformation.LocalRanks.SpecialUnitaryTangent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

open Finset Filter Matrix MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "G" => MatSU J
local notation "M" => Matrix J J ℂ
local notation "S" => specialUnitaryAlgebra J
local notation "nuSU" => specialUnitaryHaar J

/-- The actual matrix embedding, with the same topology as the Haar experiment. -/
def specialUnitaryMatrix (U : G) : M := (U : MatU J)

theorem specialUnitaryMatrix_continuous : Continuous (specialUnitaryMatrix (J := J)) :=
  continuous_subtype_val.comp continuous_subtype_val

@[simp] theorem specialUnitaryMatrix_one : specialUnitaryMatrix (1 : G) = 1 := rfl

@[simp] theorem specialUnitaryMatrix_mul (U V : G) :
    specialUnitaryMatrix (U * V) = specialUnitaryMatrix U * specialUnitaryMatrix V := rfl

@[simp] theorem specialUnitaryMatrix_exp (X : S) (t : ℝ) :
    specialUnitaryMatrix (specialUnitaryExp X t) = NormedSpace.exp (t • (X : M)) := rfl

@[simp] theorem specialUnitaryExp_zero (X : S) : specialUnitaryExp X 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • (X : M)) = 1
  exact (congrArg NormedSpace.exp (zero_smul ℝ (X : M))).trans NormedSpace.exp_zero

theorem specialUnitaryExp_add (X : S) (s t : ℝ) :
    specialUnitaryExp X (s + t) = specialUnitaryExp X s * specialUnitaryExp X t := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp ((s + t) • (X : M)) =
    NormedSpace.exp (s • (X : M)) * NormedSpace.exp (t • (X : M))
  rw [show ((s + t) • (X : M)) = s • (X : M) + t • (X : M) from add_smul s t _,
    Matrix.exp_add_of_commute _ _ (((Commute.refl (X : M)).smul_left s).smul_right t)]

/-- Normalized Haar on the literal special-unitary subgroup is right invariant as well. -/
instance specialUnitaryHaar_right : IsMulRightInvariant nuSU := by
  letI : IsProbabilityMeasure (nuSU).inv := ⟨by rw [Measure.inv_apply]; simp⟩
  have h := left_right_probabilities_eq nuSU (nuSU).inv
  rw [h]
  infer_instance

/-- Derivative along the actual left-invariant field: the flow from `U`
is right multiplication by the real-time matrix exponential. -/
def HasSUDeriv (X : S) (f f' : G → ℝ) : Prop :=
  ∀ U, HasDerivAt (fun t : ℝ => f (U * specialUnitaryExp X t)) (f' U) 0

/-- Differentiating the same orbit at a later time gives the field at the later point. -/
theorem HasSUDeriv.at_time {X : S} {f f' : G → ℝ} (h : HasSUDeriv X f f')
    (U : G) (t : ℝ) : HasDerivAt (fun s : ℝ => f (U * specialUnitaryExp X s))
      (f' (U * specialUnitaryExp X t)) t := by
  have hd := h (U * specialUnitaryExp X t)
  have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hdt : HasDerivAt (fun r : ℝ => f ((U * specialUnitaryExp X t) * specialUnitaryExp X r))
      (f' (U * specialUnitaryExp X t)) (t - t) := by simpa only [sub_self] using hd
  have he := hdt.comp t (h := fun s : ℝ => s - t) hsub
  have hshift (s : ℝ) : t + (s - t) = s := by ring
  simpa only [one_mul, mul_one, Function.comp_def, mul_assoc, ← specialUnitaryExp_add, hshift] using he

theorem HasSUDeriv.mul {X : S} {f f' g g' : G → ℝ}
    (hf : HasSUDeriv X f f') (hg : HasSUDeriv X g g') :
    HasSUDeriv X (fun U => f U * g U) (fun U => f' U * g U + f U * g' U) := by
  intro U
  simpa only [specialUnitaryExp_zero, mul_one] using (hf U).mul (hg U)

theorem HasSUDeriv.log {X : S} {f f' : G → ℝ} (hf : HasSUDeriv X f f')
    (hp : ∀ U, 0 < f U) :
    HasSUDeriv X (fun U => Real.log (f U)) (fun U => f' U / f U) := by
  intro U
  have h := hf U
  have hn : f (U * specialUnitaryExp X 0) ≠ 0 := by
    simpa only [specialUnitaryExp_zero, mul_one] using (hp U).ne'
  simpa only [specialUnitaryExp_zero, mul_one] using h.log hn

/-- Differentiation along the group flow has zero mean for normalized Haar.
The derivative bound is global along the flow because `f'` is continuous on the compact subgroup. -/
theorem HasSUDeriv.integral_eq_zero {X : S} {f f' : G → ℝ} (h : HasSUDeriv X f f')
    (hf : Continuous f) (hf' : Continuous f') : ∫ U, f' U ∂nuSU = 0 := by
  obtain ⟨B,hB⟩ := (isCompact_univ.exists_bound_of_continuousOn hf'.continuousOn)
  let F := fun (t : ℝ) (U : G) => f (U * specialUnitaryExp X t)
  let F' := fun (t : ℝ) (U : G) => f' (U * specialUnitaryExp X t)
  have htc (t : ℝ) : Continuous (F t) := hf.comp (continuous_id.mul continuous_const)
  have htc' (t : ℝ) : Continuous (F' t) := hf'.comp (continuous_id.mul continuous_const)
  have ha : ∀ t : ℝ, (∫ U, F t U ∂nuSU) = ∫ U, f U ∂nuSU := fun t =>
    integral_mul_right_eq_self f (specialUnitaryExp X t)
  have hc : HasDerivAt (fun t => ∫ U, F t U ∂nuSU) 0 0 := by
    simp_rw [ha]
    exact hasDerivAt_const _ _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := nuSU)
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => B)
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (htc t).aestronglyMeasurable)
    ((htc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((htc' 0).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U t _ => hB _ (mem_univ _))
    (integrable_const B) (Filter.Eventually.of_forall fun U t _ => h.at_time U t)).2
  simpa [F'] using hd.unique hc

/-- The left-invariant derivative is skew under integration on the actual Haar space. -/
theorem HasSUDeriv.integration_by_parts {X : S} {f f' g g' : G → ℝ}
    (hdf : HasSUDeriv X f f') (hdg : HasSUDeriv X g g')
    (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g') :
    (∫ U, f U * g' U ∂nuSU) = -(∫ U, f' U * g U ∂nuSU) := by
  have h := (hdf.mul hdg).integral_eq_zero (hf.mul hg) ((hf'.mul hg).add (hf.mul hg'))
  have hi : Integrable (fun U => f' U * g U) nuSU :=
    (hf'.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => f U * g' U) nuSU :=
    (hf.mul hg').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi hj] at h
  linarith only [h]

#print axioms specialUnitaryExp_add
#print axioms HasSUDeriv.at_time
#print axioms HasSUDeriv.integration_by_parts

end
end SeparableVolume
