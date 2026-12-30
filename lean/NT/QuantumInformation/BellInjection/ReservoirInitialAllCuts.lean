import NT.QuantumInformation.BellInjection.CommonInitialCutTests
import NT.QuantumInformation.BellInjection.NestedSiteTrace
import NT.QuantumInformation.BellInjection.CutRelabelInvariance

open Finset Matrix
open scoped Classical BigOperators ComplexOrder Matrix
namespace FastScramblers
noncomputable section

def cutUniformMatrix (A : Type*) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  (Fintype.card A:ℂ)⁻¹ • 1

lemma cutUniformMatrix_relabel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) : (cutUniformMatrix B).submatrix e e = cutUniformMatrix A := by
  unfold cutUniformMatrix
  change (Fintype.card B:ℂ)⁻¹ • ((1:Matrix B B ℂ).submatrix e e) =
    (Fintype.card A:ℂ)⁻¹ • (1:Matrix A A ℂ)
  rw [Matrix.submatrix_one_equiv,Fintype.card_congr e]

lemma traceOutRight_cutUniformMatrix {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] :
    traceOutRight (cutUniformMatrix (A×B))=cutUniformMatrix A := by
  unfold cutUniformMatrix
  rw [traceOutRight_scalar_identity,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

lemma log_card_site_basis (d : ℕ) [NeZero d] {I : Type*} [DecidableEq I] (S : Finset I) :
    Real.log (Fintype.card (CutSitesBasis (Site d) S):ℝ) =
      (S.card:ℝ)*Real.log (d:ℝ) := by
  change Real.log (Fintype.card (↥S→ZMod d):ℝ)=_
  rw [Fintype.card_fun,Fintype.card_coe,ZMod.card,Nat.cast_pow,Real.log_pow]

variable (d : ℕ) [NeZero d] {n : ℕ}

def initialPhysicalDensity (m : ℕ) (hdm : d=2*m) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    Matrix (Fin (n+1) → Site d) (Fin (n+1) → Site d) ℂ :=
  let a := sphereCoordinates (GlobalReservoirBasis d m n) ξ ∘ (globalReservoirSiteBasis d m hdm).symm
  outer a a

lemma initialPhysical_largestMarginal (m : ℕ) [NeZero m] (hdm : d=2*m) (S : ScramblingInitialLargestCut n)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    siteMarginal S.1 (initialPhysicalDensity d m hdm ξ) =
      haarOutputCut (initialHaarIdentity (InitialObservedBasis d S) (InitialUnobservedBasis d S))
        (initialReservoirCutSphere d S m hdm ξ) := by
  have hc := complexSphereReindex_coordinates (initialReservoirCutBasis d S m hdm).symm ξ
  change sphereCoordinates _ (initialReservoirCutSphere d S m hdm ξ) = _ at hc
  rw [Equiv.symm_symm] at hc
  unfold haarOutputCut initialHaarIdentity
  rw [Matrix.one_mulVec,hc]
  rfl

theorem initialPhysical_allCut_bounds (m : ℕ) [NeZero m] (hdm : d=2*m)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) {η ε : ℝ}
    (hξ : ∀ S : ScramblingInitialLargestCut n,
      commonInitialTrace d S m hdm ξ≤ε ∧ commonInitialEntropyDeficit d S m hdm ξ≤η)
    (T : Finset (Fin (n+1))) (hT : T.card≤n/2) :
    dualTraceNorm (siteMarginal T (initialPhysicalDensity d m hdm ξ)-
      cutUniformMatrix (CutSitesBasis (Site d) T))≤ε ∧
      (T.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal T (initialPhysicalDensity d m hdm ξ))≤η := by
  obtain ⟨S,hTS⟩ := initial_largestCut_extension T hT
  let D := Site d
  let U := CutSitesBasis D T
  let V := CutSitesBasis D (S.1 \ T)
  let P := siteMarginal S.1 (initialPhysicalDensity d m hdm ξ)
  let e := nestedInside hTS D
  let P' := P.submatrix e e
  have hP : P.PosSemidef := by
    unfold P
    rw [initialPhysical_largestMarginal d m hdm S ξ]
    exact haarOutputCut_posSemidef _ _
  have ht : P.trace=1 := by
    unfold P
    rw [initialPhysical_largestMarginal d m hdm S ξ]
    exact haarOutputCut_trace_one _ initialHaar_gram _
  have hP' : P'.PosSemidef := hP.submatrix _
  have ht' : P'.trace=1 := (trace_relabel_matrix e P).trans ht
  have hlarge := hξ S
  have hε : dualTraceNorm (P-cutUniformMatrix (CutSitesBasis D S.1))≤ε := by
    have hh := hlarge.1
    unfold commonInitialTrace haarCutDelta at hh
    rw [initialHaar_avg_right] at hh
    unfold P cutUniformMatrix
    rw [initialPhysical_largestMarginal d m hdm S ξ]
    exact hh
  have hη : Real.log (Fintype.card (U×V):ℝ)-vonNeumannEntropy P'≤η := by
    rw [Fintype.card_congr e,vonNeumannEntropy_relabel e hP.isHermitian,log_card_site_basis d S.1,S.2]
    have hh := hlarge.2
    unfold commonInitialEntropyDeficit at hh
    unfold P
    rw [initialPhysical_largestMarginal d m hdm S ξ]
    exact hh
  have hε' : dualTraceNorm (P'-cutUniformMatrix (U×V))≤ε := by
    have h := dualTraceNorm_relabel e (P-cutUniformMatrix (CutSitesBasis D S.1))
    change dualTraceNorm (P'- (cutUniformMatrix (CutSitesBasis D S.1)).submatrix e e)=_ at h
    rw [cutUniformMatrix_relabel] at h
    exact h.le.trans hε
  rw [siteMarginal_nested hTS]
  refine ⟨?_,?_⟩
  · have h := dualTraceNorm_partialTrace_sub_le P' (cutUniformMatrix (U×V))
    rw [traceOutRight_cutUniformMatrix] at h
    exact h.trans hε'
  · rw [← log_card_site_basis d T]
    exact (vonNeumannEntropy_deficit_traceOutRight_le hP' ht').trans hη

#print axioms initialPhysical_largestMarginal
#print axioms initialPhysical_allCut_bounds

end
end FastScramblers
