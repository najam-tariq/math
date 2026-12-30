import NT.QuantumInformation.BellInjection.PurityExpectation
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Metric Matrix WithLp
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]

abbrev ComplexUnitSphere := UnitSphere (EuclideanSpace ℂ X)

local instance realHilbertStructure : InnerProductSpace ℝ (EuclideanSpace ℂ X) :=
  InnerProductSpace.complexToReal

local instance finiteRealDimension : FiniteDimensional ℝ (EuclideanSpace ℂ X) :=
  FiniteDimensional.trans ℝ ℂ (EuclideanSpace ℂ X)

/-- The actual uniform pure-reservoir law on the complex unit sphere,
using the Euclidean volume on its underlying real Hilbert space. -/
def complexHaarInput : Measure (ComplexUnitSphere X) :=
  uniformSphere (EuclideanSpace ℂ X)

instance : IsProbabilityMeasure (complexHaarInput X) := by
  unfold complexHaarInput
  infer_instance

def asRealIsometry (u : EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X) :
    EuclideanSpace ℂ X ≃ₗᵢ[ℝ] EuclideanSpace ℂ X where
  toLinearEquiv :=
    { toEquiv := u.toEquiv
      map_add' := u.map_add
      map_smul' := fun r x => by
        change u (r • x)=r • u x
        have hr (z : EuclideanSpace ℂ X) : (r:ℂ) • z=r • z := by
          ext i
          rfl
        rw [← hr x,map_smul,hr] }
  norm_map' := u.norm_map

theorem complexHaarInput_unitary (u : EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X) :
    MeasurePreserving (sphereEquiv (asRealIsometry X u)) (complexHaarInput X) (complexHaarInput X) :=
  uniformSphere_preserving (asRealIsometry X u)

def sphereCoordinates (ξ : ComplexUnitSphere X) : X→ℂ := WithLp.ofLp ξ.1

lemma sphereCoordinates_size (ξ : ComplexUnitSphere X) :
    euclideanSize (sphereCoordinates X ξ)=1 := by
  unfold euclideanSize sphereCoordinates
  rw [WithLp.toLp_ofLp]
  exact mem_sphere_zero_iff_norm.mp ξ.2

lemma continuous_sphereCoordinate (i : X) :
    Continuous (fun ξ : ComplexUnitSphere X => sphereCoordinates X ξ i) :=
  (PiLp.continuous_apply 2 (fun _ : X => ℂ) i).comp continuous_subtype_val

lemma complexHaarInput_twoCopy_integrable (i j : X×X) :
    Integrable (fun ξ : ComplexUnitSphere X =>
      tensorSquare (outer (sphereCoordinates X ξ) (sphereCoordinates X ξ)) i j) (complexHaarInput X) := by
  letI : CompactSpace (ComplexUnitSphere X) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun ξ : ComplexUnitSphere X =>
      tensorSquare (outer (sphereCoordinates X ξ) (sphereCoordinates X ξ)) i j) :=
    ((continuous_sphereCoordinate X i.1).mul (continuous_sphereCoordinate X j.1).star).mul
      ((continuous_sphereCoordinate X i.2).mul (continuous_sphereCoordinate X j.2).star)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {A B : Type*} [Fintype A] [Fintype B]

/-- At the actual sphere probability measure, the only moment input
to the finite expected-purity calculation is the value of the
two-copy input integral; its integrability is proved separately. -/
theorem complexHaar_expected_cut_purity_of_moment (W : Matrix (A×B) X ℂ)
    (hm : matrixMean (complexHaarInput X) (fun ξ =>
      tensorSquare (outer (sphereCoordinates X ξ) (sphereCoordinates X ξ)))=inputTwoCopyMoment X) :
    (∫ ξ,squareTrace (traceOutRight (outer (W *ᵥ sphereCoordinates X ξ)
      (W *ᵥ sphereCoordinates X ξ))) ∂complexHaarInput X) =
      ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ))*
        (squareTrace (traceOutRight (averageIsometryOutput W))+
          squareTrace (traceOutLeft (averageIsometryOutput W))) :=
  expected_cut_purity_from_input_moment _ _ _ (complexHaarInput_twoCopy_integrable X) hm

#print axioms complexHaarInput_unitary
#print axioms complexHaarInput_twoCopy_integrable
#print axioms complexHaar_expected_cut_purity_of_moment

end
end FastScramblers
