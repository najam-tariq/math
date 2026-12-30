import NT.QuantumInformation.LocalRanks.TraceGeometry
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Permutation

open Matrix MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped BigOperators Matrix ENNReal
namespace SeparableVolume
noncomputable section

variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev MatU (I : Type*) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ

instance matUCompact : CompactSpace (MatU I) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) := isClosed_unitary
  let box : Set (Matrix I I ℂ) := Set.pi Set.univ (fun _ => Set.pi Set.univ
    (fun _ => Metric.closedBall (0:ℂ) 1))
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hc.of_isClosed_subset hclosed
  intro U hU
  change ∀ i∈Set.univ,∀ j∈Set.univ, U i j∈Metric.closedBall (0:ℂ) 1
  intro i _ j _
  simpa only [Metric.mem_closedBall,dist_zero_right] using entry_norm_bound_of_unitary hU i j

instance matrixMeasurableSpace : MeasurableSpace (Matrix I I ℂ) := by
  change MeasurableSpace (I→I→ℂ)
  infer_instance

instance matrixBorelSpace : BorelSpace (Matrix I I ℂ) := by
  change BorelSpace (I→I→ℂ)
  infer_instance

instance matrixSecondCountable : SecondCountableTopology (Matrix I I ℂ) := by
  change SecondCountableTopology (I→I→ℂ)
  infer_instance

instance matUSecondCountable : SecondCountableTopology (MatU I) := by
  letI : SecondCountableTopology (Matrix I I ℂ) := matrixSecondCountable I
  exact Subtype.secondCountableTopology (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ))

instance matUBorel : BorelSpace (MatU I) := by
  change BorelSpace {u : Matrix I I ℂ // u∈Matrix.unitaryGroup I ℂ}
  infer_instance

instance matUMeasurableMul : MeasurableMul₂ (MatU I) :=
  ⟨continuous_mul.measurable⟩

/-- Normalized left Haar measure on the actual compact matrix group. -/
def unitaryHaar : Measure (MatU I) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (MatU I))

instance unitaryHaar_probability : IsProbabilityMeasure (unitaryHaar I) := by
  constructor
  unfold unitaryHaar
  simpa only [PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀:=(⊤ : PositiveCompacts (MatU I))))

instance unitaryHaar_left : IsMulLeftInvariant (unitaryHaar I) := by
  unfold unitaryHaar
  infer_instance

/-- Finite invariant probability measures with opposite invariance
agree: integrate the same multiplication preimage in both orders. -/
theorem left_right_probabilities_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsMulLeftInvariant μ] [IsMulRightInvariant ν] : μ=ν := by
  apply Measure.ext
  intro s hs
  let E : Set (G×G) := (fun xy : G×G => xy.1*xy.2) ⁻¹' s
  have hE : MeasurableSet E := hs.preimage measurable_mul
  have h₁ : (ν.prod μ) E = μ s := by
    rw [Measure.prod_apply hE]
    have h (g : G) : μ (Prod.mk g ⁻¹' E)=μ s :=
      (measurePreserving_mul_left μ g).measure_preimage hs.nullMeasurableSet
    simp only [h,lintegral_const,measure_univ,mul_one]
  have h₂ : (ν.prod μ) E = ν s := by
    rw [Measure.prod_apply_symm hE]
    have h (g : G) : ν ((fun x => (x,g)) ⁻¹' E)=ν s :=
      (measurePreserving_mul_right ν g).measure_preimage hs.nullMeasurableSet
    simp only [h,lintegral_const,measure_univ,mul_one]
  exact h₁.symm.trans h₂

instance unitaryHaar_right : IsMulRightInvariant (unitaryHaar I) := by
  letI : IsProbabilityMeasure ((unitaryHaar I).inv) := ⟨by rw [Measure.inv_apply]; simp⟩
  have h := left_right_probabilities_eq (unitaryHaar I) ((unitaryHaar I).inv)
  rw [h]
  infer_instance

variable {I} {J : Type*} [Fintype J] [DecidableEq J]

theorem matU_gram (U : MatU I) : (U:Matrix I I ℂ)ᴴ*(U:Matrix I I ℂ)=1 :=
  Unitary.coe_star_mul_self U

theorem matU_cogram (U : MatU I) : (U:Matrix I I ℂ)*(U:Matrix I I ℂ)ᴴ=1 :=
  Unitary.coe_mul_star_self U

/-- Adjoining an isometric block to a square unitary gives an actual
unitary: identity on the orthogonal complement, U on the block. -/
def actOnSubspace (E : Matrix I J ℂ) (hE : Eᴴ*E=1) (U : MatU J) : MatU I :=
  ⟨1-E*Eᴴ+E*(U:Matrix J J ℂ)*Eᴴ,Matrix.mem_unitaryGroup_iff'.mpr (by
    change (1-E*Eᴴ+E*(U:Matrix J J ℂ)*Eᴴ)ᴴ*(1-E*Eᴴ+E*(U:Matrix J J ℂ)*Eᴴ)=1
    have hS : (E*Eᴴ)*(E*Eᴴ)=E*Eᴴ := by simp [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,hE]
    have hL (M : Matrix J J ℂ) : (E*Eᴴ)*(E*M*Eᴴ)=E*M*Eᴴ := by
      simp [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,hE]
    have hR (M : Matrix J J ℂ) : (E*M*Eᴴ)*(E*Eᴴ)=E*M*Eᴴ := by
      simp [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,hE]
    have hI : (E*(U:Matrix J J ℂ)ᴴ*Eᴴ)*(E*(U:Matrix J J ℂ)*Eᴴ)=E*Eᴴ := by
      simp [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,hE,← Matrix.mul_assoc (U:Matrix J J ℂ)ᴴ,
        matU_gram]
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc E]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,hS,hL,hR,hI]
    abel)⟩

theorem actOnSubspace_mul_embedding (E : Matrix I J ℂ) (hE : Eᴴ*E=1) (U : MatU J) :
    (actOnSubspace E hE U : Matrix I I ℂ)*E=E*(U:Matrix J J ℂ) := by
  change (1-E*Eᴴ+E*(U:Matrix J J ℂ)*Eᴴ)*E=_
  simp [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,hE]

theorem continuous_actOnSubspace (E : Matrix I J ℂ) (hE : Eᴴ*E=1) :
    Continuous (actOnSubspace E hE) := by
  apply Continuous.subtype_mk
  change Continuous (fun U : MatU J => 1-E*Eᴴ+E*(U:Matrix J J ℂ)*Eᴴ)
  fun_prop

/-- Right-Haar averaging over an independently chosen subgroup
element leaves the full Haar experiment unchanged, without any choice
of conditional probabilities. -/
theorem rightHaar_average
    (E : Matrix I J ℂ) (hE : Eᴴ*E=1)
    (f : MatU I→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U,∫⁻ V,f (U*actOnSubspace E hE V) ∂unitaryHaar J ∂unitaryHaar I) =
      ∫⁻ U,f U ∂unitaryHaar I := by
  let g : MatU I×MatU J→ℝ≥0∞ := fun UV => f (UV.1*actOnSubspace E hE UV.2)
  have hg : Measurable g := hf.comp
    (measurable_fst.mul ((continuous_actOnSubspace E hE).measurable.comp measurable_snd))
  rw [← lintegral_prod _ hg.aemeasurable,lintegral_prod_symm _ hg.aemeasurable]
  change (∫⁻ V,∫⁻ U,f (U*actOnSubspace E hE V) ∂unitaryHaar I ∂unitaryHaar J)=_
  simp only [lintegral_mul_right_eq_self,lintegral_const,measure_univ,mul_one]

#print axioms matUCompact
#print axioms unitaryHaar_right
#print axioms rightHaar_average
end
end SeparableVolume
