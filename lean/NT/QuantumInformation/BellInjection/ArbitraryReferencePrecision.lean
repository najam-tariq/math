import NT.QuantumInformation.BellInjection.ReferenceCovariance
import NT.QuantumInformation.BellInjection.GrowingPhysicalPrecision
import NT.QuantumInformation.BellInjection.FixedPhysicalPrecision

open Finset Matrix Filter
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {X : Type*} [Fintype X]

/-- Turn an explicitly normalized coordinate vector into a unit-sphere input. -/
def coordinateUnitSphere (v : X→ℂ) (hv : euclideanSize v=1) : ComplexUnitSphere X :=
  ⟨WithLp.toLp 2 v,mem_sphere_zero_iff_norm.mpr hv⟩

@[simp] lemma coordinateUnitSphere_coordinates (v : X→ℂ) (hv : euclideanSize v=1) :
    sphereCoordinates _ (coordinateUnitSphere v hv)=v := rfl

variable (d : ℕ) [NeZero d] {n : ℕ} (m : ℕ) [NeZero m] (hdm : d=2*m)
variable {P R : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype R] [DecidableEq R] [Nonempty R]

/-- The exact two evolved observables in the pure-input statement. -/
def pureCutTraceDistance (S : Finset (ScramblingSites n)) (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  dualTraceNorm (referenceSiteMarginal S (finalPhysicalDensity d m hdm g t ψ ξ) -
    withUniform (CutSitesBasis (Site d) S)
      (referenceMarginal d (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ))))

def pureCutEntropyDeficit (S : Finset (ScramblingSites n)) (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  (S.card:ℝ)*Real.log (d:ℝ) -
    vonNeumannEntropy (siteMarginal S (traceOutLeft (finalPhysicalDensity d m hdm g t ψ ξ)))

theorem pureCutObservables_isometric (L : Matrix R P ℂ) (hL : Lᴴ*L=1)
    (ψ : ComplexUnitSphere (P×Site d)) (φ : ComplexUnitSphere (R×Site d))
    (hφ : referenceTensor L (Site d) *ᵥ sphereCoordinates _ ψ=sphereCoordinates _ φ)
    (S : Finset (ScramblingSites n)) (g t : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    pureCutTraceDistance d m hdm S g t φ ξ=pureCutTraceDistance d m hdm S g t ψ ξ ∧
      pureCutEntropyDeficit d m hdm S g t φ ξ=pureCutEntropyDeficit d m hdm S g t ψ ξ := by
  have hOut := finalPhysicalDensity_referenceTensor d m hdm L ψ φ hφ ξ g t
  have hIn : referenceMarginal d (outer (sphereCoordinates _ φ) (sphereCoordinates _ φ)) =
      L*referenceMarginal d (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ))*Lᴴ := by
    rw [← hφ,outer_output]
    exact traceOutRight_referenceTensor L _
  constructor
  · unfold pureCutTraceDistance
    rw [hOut,hIn,referenceSiteMarginal_referenceTensor,withUniform_referenceTensor,
      ← Matrix.sub_mul,← Matrix.mul_sub]
    exact dualTraceNorm_isometric_sandwich _ (referenceTensor_gram L hL) _
  · unfold pureCutEntropyDeficit
    rw [hOut,traceOutLeft_referenceTensor L hL]

/-- The same chosen reservoir controls every finite pure input reference.
The support, rather than the reference's original dimension, is embedded
isometrically in a reference the size of the appended site. -/
theorem pureCutObservables_arbitraryReference
    (S : Finset (ScramblingSites n)) (g t : ℝ) (ε : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n))
    (hsmall : ∀ ψ : ComplexUnitSphere (Site d×Site d),
      pureCutTraceDistance d m hdm S g t ψ ξ≤ε ∧ pureCutEntropyDeficit d m hdm S g t ψ ξ≤ε)
    (φ : ComplexUnitSphere (R×Site d)) :
    pureCutTraceDistance d m hdm S g t φ ξ≤ε ∧ pureCutEntropyDeficit d m hdm S g t φ ξ≤ε := by
  obtain ⟨k,L,J,v,hL,hJ,hv,hφ⟩ :=
    reference_support_compression (sphereCoordinates _ φ) (sphereCoordinates_size _ φ)
  haveI : Nonempty (Fin k) := by
    by_contra h
    haveI : IsEmpty (Fin k) := not_nonempty_iff.mp h
    have hh := euclideanSize_sq v
    rw [hv,Finset.sum_of_isEmpty] at hh
    norm_num at hh
  let ψ := coordinateUnitSphere v hv
  let ψpad := coordinateUnitSphere (referenceTensor J (Site d) *ᵥ v)
    ((referenceTensor_mulVec_norm J hJ v).trans hv)
  have hL' := pureCutObservables_isometric d m hdm L hL ψ φ hφ S g t ξ
  have hJ' := pureCutObservables_isometric d m hdm J hJ ψ ψpad rfl S g t ξ
  rw [hL'.1,hL'.2,← hJ'.1,← hJ'.2]
  exact hsmall ψpad

theorem AllPhysicalCutPrecision.changeReference (γ T ε : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n))
    (h : AllPhysicalCutPrecision d n m (R:=Site d) hdm γ T ε ξ) :
    AllPhysicalCutPrecision d n m (R:=R) hdm γ T ε ξ := by
  refine ⟨h.1,?_⟩
  intro S φ t hS ht
  exact pureCutObservables_arbitraryReference d m hdm S (collectiveScale γ n) t ε ξ
    (fun ψ => h.2 S ψ t hS ht) φ

#print axioms pureCutObservables_isometric
#print axioms pureCutObservables_arbitraryReference
#print axioms AllPhysicalCutPrecision.changeReference

end
end FastScramblers
