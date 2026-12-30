import NT.QuantumInformation.BellInjection.ComplexHaarInput

open Set Metric MeasureTheory WithLp
open scoped Classical ENNReal Pointwise
namespace FastScramblers
noncomputable section

section RealSphere
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def sphereTransport (u : E ≃ₗᵢ[ℝ] F) : UnitSphere E ≃ UnitSphere F :=
  u.toEquiv.subtypeEquiv (fun x => by simp [UnitSphere,mem_sphere_zero_iff_norm])

lemma sphereTransport_measurable (u : E ≃ₗᵢ[ℝ] F) : Measurable (sphereTransport u) :=
  (u.continuous.measurable.comp measurable_subtype_coe).subtype_mk

lemma sphereTransport_preimage_cone (u : E ≃ₗᵢ[ℝ] F) (s : Set (UnitSphere F)) :
    (u : E→F) ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s : Set F)) =
      Ioo (0:ℝ) 1 • ((↑) '' ((sphereTransport u) ⁻¹' s)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,y,⟨z,hz,rfl⟩,he⟩ := Set.mem_smul.mp hx
    apply Set.mem_smul.mpr
    refine ⟨t,ht,u.symm z.1,⟨(sphereTransport u).symm z,?_,rfl⟩,?_⟩
    · change sphereTransport u ((sphereTransport u).symm z)∈s
      rwa [Equiv.apply_symm_apply]
    · apply u.injective
      rw [map_smul,u.apply_symm_apply]
      exact he
  · intro hx
    obtain ⟨t,ht,y,⟨z,hz,rfl⟩,he⟩ := Set.mem_smul.mp hx
    change sphereTransport u z∈s at hz
    apply Set.mem_smul.mpr
    refine ⟨t,ht,u z.1,⟨sphereTransport u z,hz,rfl⟩,?_⟩
    rw [← map_smul,he]

/-- Transporting between two isometric spaces preserves their actual
normalized cone measures. The spaces need not use the same index type. -/
theorem uniformSphere_transport (u : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (sphereTransport u) (uniformSphere E) (uniformSphere F) := by
  let μ : Measure (UnitSphere E) := (volume : Measure E).toSphere
  let ν : Measure (UnitSphere F) := (volume : Measure F).toSphere
  have hm := sphereTransport_measurable u
  have hmap : μ.map (sphereTransport u)=ν := by
    ext s hs
    rw [Measure.map_apply hm hs,Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs,
      u.toLinearEquiv.finrank_eq,← sphereTransport_preimage_cone]
    exact congrArg (fun t : ℝ≥0∞ => (Module.finrank ℝ F:ℝ≥0∞)*t)
      (u.measurePreserving.measure_preimage_equiv (f := u.toMeasurableEquiv) _)
  have hmass : μ Set.univ=ν Set.univ := by
    have he := congrArg (fun z : Measure (UnitSphere F) => z Set.univ) hmap
    change (μ.map (sphereTransport u)) Set.univ=ν Set.univ at he
    rwa [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ] at he
  refine ⟨hm,?_⟩
  change (((μ Set.univ)⁻¹ • μ).map (sphereTransport u))=(ν Set.univ)⁻¹ • ν
  rw [Measure.map_smul,hmap,hmass]

end RealSphere

section ComplexSphere
variable {I K : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] [Nonempty K]

local instance realCoordHilbert (Z : Type*) [Fintype Z] : InnerProductSpace ℝ (EuclideanSpace ℂ Z) :=
  InnerProductSpace.complexToReal

local instance realCoordFinite (Z : Type*) [Fintype Z] : FiniteDimensional ℝ (EuclideanSpace ℂ Z) :=
  FiniteDimensional.trans ℝ ℂ (EuclideanSpace ℂ Z)

def realCoordinateReindex (e : I ≃ K) : EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ K := by
  let u := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  exact
    { toLinearEquiv :=
        { toEquiv := u.toEquiv
          map_add' := u.map_add
          map_smul' := fun r x => by
            change u (r • x)=r • u x
            have h₁ : (r:ℂ) • x=(r • x : EuclideanSpace ℂ I) := by ext i; rfl
            have h₂ : (r:ℂ) • u x=(r • u x : EuclideanSpace ℂ K) := by ext i; rfl
            exact (congrArg u h₁.symm).trans ((u.map_smul _ _).trans h₂) }
      norm_map' := u.norm_map }

def complexSphereReindex (e : I ≃ K) : ComplexUnitSphere I ≃ ComplexUnitSphere K :=
  sphereTransport (realCoordinateReindex e)

theorem complexSphereReindex_Haar (e : I ≃ K) :
    MeasurePreserving (complexSphereReindex e) (complexHaarInput I) (complexHaarInput K) :=
  uniformSphere_transport (realCoordinateReindex e)

theorem complexSphereReindex_coordinates (e : I ≃ K) (ξ : ComplexUnitSphere I) :
    sphereCoordinates K (complexSphereReindex e ξ) =
      (sphereCoordinates I ξ) ∘ e.symm := rfl

end ComplexSphere

#print axioms uniformSphere_transport
#print axioms complexSphereReindex_Haar
#print axioms complexSphereReindex_coordinates

end
end FastScramblers
