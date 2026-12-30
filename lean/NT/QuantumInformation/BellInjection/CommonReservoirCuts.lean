import NT.QuantumInformation.BellInjection.BathBasisEnumeration
import NT.QuantumInformation.BellInjection.HaarCoordinateTransport
import NT.QuantumInformation.BellInjection.ReservoirCutLayout
import NT.QuantumInformation.BellInjection.PhysicalObservableInterpolation

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {R J K : Type*} [Fintype R] [DecidableEq R] [Fintype J] [Fintype K]

def bathRelabel (m : ℕ) (e : J ≃ K) : BathBasis J m ≃ BathBasis K m :=
  e.arrowCongr (Equiv.refl _)

def reservoirRelabel (m : ℕ) (e : J ≃ K) : ReservoirBasis d J m ≃ ReservoirBasis d K m :=
  Equiv.prodCongr (Equiv.refl _) (bathRelabel m e)

def referenceOutputRelabel (m : ℕ) (e : J ≃ K) :
    ReferencedPhysical R d J m ≃ ReferencedPhysical R d K m :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (bathRelabel m e))

lemma bathField_relabel (m : ℕ) (e : J ≃ K) (σ : BathBasis J m) :
    bathField (bathRelabel m e σ)=bathField σ := by
  unfold bathField
  exact e.symm.sum_comp (fun x => bathSign (σ x))

theorem referencedPropagator_relabel (m : ℕ) (g t : ℝ) (e : J ≃ K) :
    (referencedPropagator d (R := R) (J := K) m g t).submatrix
      (referenceOutputRelabel d m e) (referenceOutputRelabel d m e) =
      referencedPropagator d (J := J) m g t := by
  ext ⟨r,⟨u,σ⟩⟩ ⟨s,⟨v,τ⟩⟩
  change referenceLift
      (NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := K) m g))
        (r,(u,bathRelabel m e σ)) (s,(v,bathRelabel m e τ)) =
    referenceLift (NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g))
      (r,(u,σ)) (s,(v,τ))
  rw [physical_evolution_blocks,physical_evolution_blocks,referenceLift_apply,referenceLift_apply]
  by_cases hrs : r=s
  · simp only [if_pos hrs,Matrix.blockDiagonal_apply,Equiv.apply_eq_iff_eq,bathField_relabel]
  · simp [hrs]

theorem reservoirInjection_relabel (m : ℕ) (ψ : R×Site d→ℂ) (e : J ≃ K) :
    (reservoirInjection d (J := K) m ψ).submatrix
      (referenceOutputRelabel d m e) (reservoirRelabel d m e) =
        reservoirInjection d (J := J) m ψ := by
  ext ⟨r,⟨⟨u,v⟩,σ⟩⟩ ⟨c,τ⟩
  change (if (reservoirRelabel d m e (v,σ))=reservoirRelabel d m e (c,τ) then ψ (r,u) else 0)
    = (if (v,σ)=(c,τ) then ψ (r,u) else 0)
  simp only [Equiv.apply_eq_iff_eq]

/-- Relabeling spectators commutes with the actual input insertion and
time evolution. Thus each cut is a reindexing of one global model. -/
theorem pureReservoirOutput_relabel (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) (e : J ≃ K) :
    (pureReservoirOutput d (J := K) m g t ψ).submatrix
      (referenceOutputRelabel d m e) (reservoirRelabel d m e) =
        pureReservoirOutput d (J := J) m g t ψ := by
  unfold pureReservoirOutput
  rw [← Matrix.submatrix_mul_equiv _ _ _ (referenceOutputRelabel d (R := R) m e),
    referencedPropagator_relabel,reservoirInjection_relabel]

lemma averageIsometryOutput_col_relabel {A I K : Type*} [Fintype I] [Fintype K]
    (W : Matrix A K ℂ) (e : I ≃ K) :
    averageIsometryOutput (W.submatrix id e)=averageIsometryOutput W := by
  unfold averageIsometryOutput
  rw [Fintype.card_congr e]
  congr 1
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact e.sum_comp (fun k => W i k*star (W j k))

section canonical
variable {n : ℕ} (S : ScramblingLargestCut n)

abbrev GlobalReservoirBasis (d m n : ℕ) := ReservoirBasis d (Fin n) m

def cutReferenceOutputEquiv (m : ℕ) :
    (PhysicalCutIndex R (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m ×
      PhysicalComplementIndex (ScramblingHiddenHubs S d) (ScramblingHiddenBath S) m) ≃
    ReferencedPhysical R d (Fin n) m :=
  (physicalCutEquiv d m (scramblingHubPartition S d)).trans
    (referenceOutputRelabel d m (scramblingSpectatorPartition S))

/-- The same reservoir index type is used for every cut S; only
output rows are changed. -/
def commonReservoirCutOutput (m : ℕ) [NeZero m] (g t : ℝ) (ψ : R×Site d→ℂ) :
    Matrix (PhysicalCutIndex R (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m ×
      PhysicalComplementIndex (ScramblingHiddenHubs S d) (ScramblingHiddenBath S) m)
      (GlobalReservoirBasis d m n) ℂ :=
  (pureReservoirOutput d (J := Fin n) m g t ψ).submatrix (cutReferenceOutputEquiv d (R := R) S m) id

local instance (priority := high) {U V : Type*} : DecidableEq (U⊕V) :=
  fun a b => Classical.propDecidable (a=b)

def reservoirCutSphereReindex (m : ℕ) :
    ComplexUnitSphere (GlobalReservoirBasis d m n) ≃
      ComplexUnitSphere (ReservoirBasis d (ScramblingVisibleBath S ⊕ ScramblingHiddenBath S) m) :=
  complexSphereReindex (reservoirRelabel d m (scramblingSpectatorPartition S)).symm

theorem reservoirCutSphereReindex_Haar (m : ℕ) [NeZero m] :
    MeasurePreserving (reservoirCutSphereReindex d S m)
      (complexHaarInput (GlobalReservoirBasis d m n))
      (complexHaarInput (ReservoirBasis d (ScramblingVisibleBath S ⊕ ScramblingHiddenBath S) m)) :=
  complexSphereReindex_Haar _

theorem commonReservoirCutOutput_relabel (m : ℕ) [NeZero m] (g t : ℝ) (ψ : R×Site d→ℂ) :
    (commonReservoirCutOutput d S m g t ψ).submatrix id
      (reservoirRelabel d m (scramblingSpectatorPartition S)) =
    physicalCutReservoirOutput d m g t ψ (scramblingHubPartition S d) := by
  unfold commonReservoirCutOutput physicalCutReservoirOutput cutReferenceOutputEquiv
  rw [← pureReservoirOutput_relabel d m g t ψ (scramblingSpectatorPartition S)]
  rfl

theorem commonReservoir_trace_test_relabel (m : ℕ) [NeZero m] (g t : ℝ) (ψ : R×Site d→ℂ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    haarCutDelta (commonReservoirCutOutput d S m g t ψ) ξ =
      haarCutDelta (physicalCutReservoirOutput d m g t ψ (scramblingHubPartition S d))
        (reservoirCutSphereReindex d S m ξ) := by
  rw [← commonReservoirCutOutput_relabel]
  unfold haarCutDelta haarOutputCut
  rw [averageIsometryOutput_col_relabel,Matrix.submatrix_mulVec_equiv]
  have hc := complexSphereReindex_coordinates (reservoirRelabel d m (scramblingSpectatorPartition S)).symm ξ
  change sphereCoordinates _ (reservoirCutSphereReindex d S m ξ) = _ at hc
  rw [hc,Equiv.symm_symm,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    Function.comp_id]

def commonReservoirEntropyOutput (m : ℕ) [NeZero m] (g t : ℝ) (ψ : R×Site d→ℂ) :
    Matrix (PhysicalCutNoRefIndex (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m ×
      PhysicalCutIndex R (ScramblingHiddenHubs S d) (ScramblingHiddenBath S) m)
      (GlobalReservoirBasis d m n) ℂ :=
  (commonReservoirCutOutput d S m g t ψ).submatrix (moveCutReference m) id

theorem commonReservoirEntropyOutput_relabel (m : ℕ) [NeZero m] (g t : ℝ) (ψ : R×Site d→ℂ) :
    (commonReservoirEntropyOutput d S m g t ψ).submatrix id
      (reservoirRelabel d m (scramblingSpectatorPartition S)) =
    physicalEntropyCutReservoirOutput d m g t ψ (scramblingHubPartition S d) := by
  unfold commonReservoirEntropyOutput physicalEntropyCutReservoirOutput
  rw [← commonReservoirCutOutput_relabel]
  rfl

theorem commonReservoir_entropy_test_relabel (m : ℕ) [NeZero m] (g t : ℝ) (ψ : R×Site d→ℂ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    haarOutputCut (commonReservoirEntropyOutput d S m g t ψ) ξ =
      haarOutputCut (physicalEntropyCutReservoirOutput d m g t ψ (scramblingHubPartition S d))
        (reservoirCutSphereReindex d S m ξ) := by
  rw [← commonReservoirEntropyOutput_relabel]
  unfold haarOutputCut
  rw [Matrix.submatrix_mulVec_equiv]
  have hc := complexSphereReindex_coordinates
    (reservoirRelabel d m (scramblingSpectatorPartition S)).symm ξ
  change sphereCoordinates _ (reservoirCutSphereReindex d S m ξ) = _ at hc
  rw [hc,Equiv.symm_symm,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    Function.comp_id]

end canonical

#print axioms pureReservoirOutput_relabel
#print axioms reservoirCutSphereReindex_Haar
#print axioms commonReservoir_trace_test_relabel
#print axioms commonReservoir_entropy_test_relabel

end
end FastScramblers
