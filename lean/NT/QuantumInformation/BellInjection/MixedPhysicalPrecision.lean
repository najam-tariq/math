import NT.QuantumInformation.BellInjection.ArbitraryReferencePrecision
import Mathlib.LinearAlgebra.Matrix.Reindex

open Finset Matrix Filter
open scoped Classical BigOperators Matrix Kronecker ComplexOrder
namespace FastScramblers
noncomputable section
set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype B]

def traceOutRightLinear : Matrix (A×B) (A×B) ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun := traceOutRight
  map_add' M N := by
    ext a b
    exact Finset.sum_add_distrib
  map_smul' c M := by
    ext a b
    exact (Finset.mul_sum Finset.univ _ _).symm

variable (d : ℕ) [NeZero d] {n : ℕ} (m : ℕ) [NeZero m] (hdm : d=2*m)
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

abbrev PhysicalArrayDensityBasis (R : Type*) (d n : ℕ) := R×(ScramblingSites n→Site d)

/-- Tensor a referenced input density with the chosen pure reservoir,
conjugate by the physical propagator, and relabel into site coordinates. -/
def finalPhysicalDensityLinear (g t : ℝ) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    Matrix (R×Site d) (R×Site d) ℂ →ₗ[ℂ]
      Matrix (PhysicalArrayDensityBasis R d n) (PhysicalArrayDensityBasis R d n) ℂ :=
  let χ := sphereCoordinates _ ξ
  let E := injectionLayout d R (Fin n) m
  let G := referencePhysicalSiteArray (n:=n) d m hdm R
  let U := referencedPropagator d (R:=R) (J:=Fin n) m g t
  let conjugate : Matrix _ _ ℂ →ₗ[ℂ] Matrix _ _ ℂ := {
    toFun := fun M => U*M*Uᴴ
    map_add' := fun M N => by rw [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun c M => by simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul] }
  (Matrix.reindexLinearEquiv ℂ ℂ G G).toLinearMap ∘ₗ conjugate ∘ₗ
    (Matrix.reindexLinearEquiv ℂ ℂ E.symm E.symm).toLinearMap ∘ₗ
    (Matrix.kroneckerBilinear (R:=ℂ)).flip (outer χ χ)

theorem finalPhysicalDensityLinear_pure (g t : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) (ψ : ComplexUnitSphere (R×Site d)) :
    finalPhysicalDensityLinear d m hdm g t ξ
      (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ)) =
    finalPhysicalDensity d m hdm g t ψ ξ := by
  let χ := sphereCoordinates _ ξ
  let v := sphereCoordinates _ ψ
  let E := injectionLayout d R (Fin n) m
  let G := referencePhysicalSiteArray (n:=n) d m hdm R
  let U := referencedPropagator d (R:=R) (J:=Fin n) m g t
  let w := reservoirInjection d m v *ᵥ χ
  have h : ((outer v v ⊗ₖ outer χ χ).submatrix E E)=outer w w := by
    ext i j
    unfold w
    rw [reservoirInjection_value]
    change (v (E i).1*star (v (E j).1))*(χ (E i).2*star (χ (E j).2)) =
      (v (E i).1*χ (E i).2)*star (v (E j).1*χ (E j).2)
    rw [StarMul.star_mul]
    ring
  change (U*((outer v v ⊗ₖ outer χ χ).submatrix E E)*Uᴴ).submatrix G.symm G.symm =
    outer (((U*reservoirInjection d m v) *ᵥ χ) ∘ G.symm)
      (((U*reservoirInjection d m v) *ᵥ χ) ∘ G.symm)
  rw [h,← outer_output,← Matrix.mulVec_mulVec]
  rfl

/-- The full referenced output cut minus the uniform comparator.
Both terms use the same input density, and their difference is linear. -/
def mixedPhysicalCutDeviation (S : Finset (ScramblingSites n)) (g t : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    Matrix (R×Site d) (R×Site d) ℂ →ₗ[ℂ]
      Matrix (R×CutSitesBasis (Site d) S) (R×CutSitesBasis (Site d) S) ℂ :=
  let E := referenceSiteCutEquiv R S (Site d)
  let U := (Fintype.card (CutSitesBasis (Site d) S):ℂ)⁻¹ •
    (1 : Matrix (CutSitesBasis (Site d) S) (CutSitesBasis (Site d) S) ℂ)
  (traceOutRightLinear ∘ₗ (Matrix.reindexLinearEquiv ℂ ℂ E.symm E.symm).toLinearMap ∘ₗ
      finalPhysicalDensityLinear d m hdm g t ξ) -
    ((Matrix.kroneckerBilinear (R:=ℂ)).flip U ∘ₗ traceOutRightLinear)

lemma mixedPhysicalCutDeviation_apply (S : Finset (ScramblingSites n)) (g t : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) (ρ : Matrix (R×Site d) (R×Site d) ℂ) :
    mixedPhysicalCutDeviation d m hdm S g t ξ ρ =
      referenceSiteMarginal S (finalPhysicalDensityLinear d m hdm g t ξ ρ) -
        withUniform (CutSitesBasis (Site d) S) (referenceMarginal d ρ) := by
  have he : (traceOutRight ρ ⊗ₖ ((Fintype.card (CutSitesBasis (Site d) S):ℂ)⁻¹ •
    (1 : Matrix (CutSitesBasis (Site d) S) (CutSitesBasis (Site d) S) ℂ))) =
        withUniform (CutSitesBasis (Site d) S) (referenceMarginal d ρ) := by
    ext ⟨r,a⟩ ⟨s,b⟩
    rw [withUniform_apply]
    change referenceMarginal d ρ r s * ((Fintype.card (CutSitesBasis (Site d) S):ℂ)⁻¹*
      (1 : Matrix (CutSitesBasis (Site d) S) (CutSitesBasis (Site d) S) ℂ) a b) = _
    by_cases h : a=b <;> simp [h,Matrix.one_apply,div_eq_mul_inv]
  rw [← he]
  rfl

lemma mixedPhysicalCutDeviation_pure (S : Finset (ScramblingSites n)) (g t : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) (ψ : ComplexUnitSphere (R×Site d)) :
    dualTraceNorm (mixedPhysicalCutDeviation d m hdm S g t ξ
      (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ))) =
      pureCutTraceDistance d m hdm S g t ψ ξ := by
  rw [mixedPhysicalCutDeviation_apply,finalPhysicalDensityLinear_pure]
  rfl

/-- A positive trace-one matrix is a convex mixture of the unit vectors
given by its Hermitian eigenbasis. -/
theorem spectral_pure_mixture {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : Matrix X X ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    ∃ (p : X→ℝ) (ψ : X→ComplexUnitSphere X),
      (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
        ρ=∑ i,(p i:ℂ) • outer (sphereCoordinates _ (ψ i)) (sphereCoordinates _ (ψ i)) := by
  let U := (hρ.isHermitian.eigenvectorUnitary : Matrix X X ℂ)
  let p := hρ.isHermitian.eigenvalues
  let v := fun i => U.col i
  have hv (i : X) : euclideanSize (v i)=1 := by
    change euclideanSize (U.col i)=1
    rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
    exact hρ.isHermitian.eigenvectorBasis.orthonormal.1 i
  refine ⟨p,fun i => coordinateUnitSphere (v i) (hv i),hρ.eigenvalues_nonneg,
    sum_eigenvalues_eq_one hρ.isHermitian ht,?_⟩
  have hs : ρ=U*Matrix.diagonal (fun i => (p i:ℂ))*Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_apply,U,p]
      using hρ.isHermitian.spectral_theorem
  rw [hs]
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,coordinateUnitSphere_coordinates,outer,v,Matrix.col_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The same reservoir controls the trace distance of every mixed
input on an arbitrary finite reference. -/
theorem mixedPhysicalCutPrecision (S : Finset (ScramblingSites n)) (g t ε : ℝ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n))
    (hpure : ∀ ψ : ComplexUnitSphere (R×Site d),pureCutTraceDistance d m hdm S g t ψ ξ≤ε)
    (ρ : Matrix (R×Site d) (R×Site d) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    dualTraceNorm (mixedPhysicalCutDeviation d m hdm S g t ξ ρ)≤ε := by
  obtain ⟨p,ψ,hp,hpt,he⟩ := spectral_pure_mixture ρ hρ ht
  let K := mixedPhysicalCutDeviation d m hdm S g t ξ (R:=R)
  let M := fun i => K (outer (sphereCoordinates _ (ψ i)) (sphereCoordinates _ (ψ i)))
  have hm (i) : TraceBound (M i) ε := by
    apply (dualTraceNorm_le_iff _ _).mp
    change dualTraceNorm (mixedPhysicalCutDeviation d m hdm S g t ξ
      (outer (sphereCoordinates _ (ψ i)) (sphereCoordinates _ (ψ i))))≤ε
    rw [mixedPhysicalCutDeviation_pure]
    exact hpure (ψ i)
  have hw (i) : TraceBound ((p i:ℂ) • M i) (p i*ε) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)] using (hm i).smul (p i:ℂ)
  change dualTraceNorm (K ρ)≤ε
  rw [he,map_sum]
  simp only [map_smul]
  apply (dualTraceNorm_le_iff _ _).mpr
  have hf := TraceBound.sum Finset.univ (fun i => (p i:ℂ) • M i) (fun i => p i*ε) (fun i _ => hw i)
  rwa [← Finset.sum_mul,hpt,one_mul] at hf

#print axioms finalPhysicalDensityLinear_pure
#print axioms spectral_pure_mixture
#print axioms mixedPhysicalCutPrecision

end
end FastScramblers
