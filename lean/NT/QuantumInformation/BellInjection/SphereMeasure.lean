import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Metric MeasureTheory
open scoped Classical ENNReal Pointwise
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

def sphereEquiv (u : E≃ₗᵢ[ℝ]E) : UnitSphere E≃UnitSphere E :=
  u.toEquiv.subtypeEquiv (fun x => by simp [UnitSphere,mem_sphere_zero_iff_norm])

lemma sphereEquiv_val (u : E≃ₗᵢ[ℝ]E) (x : UnitSphere E) :
    ((sphereEquiv u x).1 : E)=u x.1 := rfl

lemma sphereEquiv_symm_val (u : E≃ₗᵢ[ℝ]E) (x : UnitSphere E) :
    (((sphereEquiv u).symm x).1 : E)=u.symm x.1 := rfl

lemma sphereEquiv_measurable (u : E≃ₗᵢ[ℝ]E) : Measurable (sphereEquiv u) :=
  (u.continuous.measurable.comp measurable_subtype_coe).subtype_mk

lemma isometry_preimage_cone (u : E≃ₗᵢ[ℝ]E) (s : Set (UnitSphere E)) :
    (u : E→E) ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s : Set E)) =
      Ioo (0:ℝ) 1 • ((↑) '' ((sphereEquiv u) ⁻¹' s)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,y,⟨z,hz,rfl⟩,he⟩ := Set.mem_smul.mp hx
    apply Set.mem_smul.mpr
    refine ⟨t,ht,u.symm z.1,⟨(sphereEquiv u).symm z,?_,rfl⟩,?_⟩
    · change sphereEquiv u ((sphereEquiv u).symm z)∈s
      rwa [Equiv.apply_symm_apply]
    · apply u.injective
      rw [map_smul,u.apply_symm_apply]
      exact he
  · intro hx
    obtain ⟨t,ht,y,⟨z,hz,rfl⟩,he⟩ := Set.mem_smul.mp hx
    change sphereEquiv u z∈s at hz
    apply Set.mem_smul.mpr
    refine ⟨t,ht,u z.1,⟨sphereEquiv u z,hz,rfl⟩,?_⟩
    rw [← map_smul,he]

/-- Cone measure induced by real Euclidean volume is invariant under
every linear isometry, hence also under restrictions of complex
unitary operators to the real underlying space. -/
theorem volumeSphere_preserving (u : E≃ₗᵢ[ℝ]E) :
    MeasurePreserving (sphereEquiv u) ((volume : Measure E).toSphere) ((volume : Measure E).toSphere) := by
  refine ⟨sphereEquiv_measurable u,?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv_measurable u) hs,
    Measure.toSphere_apply' _ ((sphereEquiv_measurable u) hs),Measure.toSphere_apply' _ hs]
  rw [← isometry_preimage_cone]
  exact congrArg (fun x : ℝ≥0∞ => (Module.finrank ℝ E:ℝ≥0∞)*x)
    (u.measurePreserving.measure_preimage_equiv (f := u.toMeasurableEquiv) _)

/-- The normalized probability law on an actual Euclidean unit
sphere, without a moment postulate. -/
def uniformSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (UnitSphere E) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

instance [Nontrivial E] : IsProbabilityMeasure (uniformSphere E) := by
  refine ⟨?_⟩
  unfold uniformSphere
  rw [Measure.smul_apply,smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · intro h
    exact (Measure.toSphere_ne_zero (volume : Measure E)) (Measure.measure_univ_eq_zero.mp h)
  · exact (measure_lt_top _ _).ne

theorem uniformSphere_preserving (u : E≃ₗᵢ[ℝ]E) :
    MeasurePreserving (sphereEquiv u) (uniformSphere E) (uniformSphere E) := by
  refine ⟨sphereEquiv_measurable u,?_⟩
  unfold uniformSphere
  rw [Measure.map_smul,(volumeSphere_preserving u).map_eq]

#print axioms volumeSphere_preserving
#print axioms uniformSphere_preserving

end
end FastScramblers
