import NT.QuantumInformation.BellInjection.JointReservoirSelection

open Finset Matrix Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {R O J U V : Type*} [Fintype R] [DecidableEq R] [Fintype O] [Fintype J]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]

def physicalCutUniform (m : ℕ) (ψ : R×Site d→ℂ) :
    Matrix (PhysicalCutIndex R U O m) (PhysicalCutIndex R U O m) ℂ :=
  withUniform (BathBasis O m) (withUniform U (referenceMarginal d (outer ψ ψ)))

def uniformCutError (γ T : ℝ) : ℝ :=
  (d:ℝ)^4*dephasingEnvelope d γ T (1/4)

/-- The mixed-reservoir comparator is uniformly close in trace norm
to the original reference marginal tensored with the maximally mixed
physical cut. This is separate from the pure-state fluctuation bound. -/
theorem physicalObservedCut_to_uniform_traceBound (m n : ℕ) [NeZero m]
    (hdm : d=2*m) (hn : 0<n) {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T)
    (ht₀ : T≤t) (ht₁ : t≤2*T) (hsize : (4*γ*T)^2≤(n:ℝ))
    (hhidden : (1/4:ℝ)*(n:ℝ)≤(Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V ≃ Hubs d) :
    TraceBound (physicalObservedCut d (O := O) (J := J) m (collectiveScale γ n) t ψ e -
      physicalCutUniform d (O := O) (U := U) m ψ) (uniformCutError d γ T) := by
  let g := collectiveScale γ n
  let P := withUniform U (referenceMarginal d (outer ψ ψ))
  let v := uniformBathMass O m
  let E := uniformCutError d γ T
  have hV : v=(Fintype.card (BathBasis O m):ℂ)⁻¹ := by
    unfold v uniformBathMass
    rw [Fintype.card_fun,bathSite_card,Nat.cast_pow]
  have hQ : physicalCutUniform d (O := O) (U := U) m ψ=
      Matrix.blockDiagonal (fun _ : BathBasis O m => v • P) := by
    unfold physicalCutUniform withUniform
    change (Fintype.card (BathBasis O m):ℂ)⁻¹ • Matrix.blockDiagonal (fun _ : BathBasis O m => P)=_
    rw [← hV,← Matrix.blockDiagonal_smul]
    rfl
  have hblk (σ : BathBasis O m) : TraceBound
      (retainedReferenceBlock d (J := J) m g t (bathField σ) ψ e-P) E := by
    have he := retainedReference_trace_error d (J := J) m n
      (visible := bathField σ) (c := 1/4) hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ (keepReferenceMap d e)
    rw [pinched_cut_with_reference d ψ e] at he
    exact he
  rw [physicalObservedCut_blocks,hQ,← Matrix.blockDiagonal_sub]
  have h := TraceBound.blockDiagonal
    (fun σ : BathBasis O m => v • retainedReferenceBlock d (J := J) m g t (bathField σ) ψ e-v • P)
    (fun _ => ‖v‖*E) (fun σ => by
      change TraceBound (v • retainedReferenceBlock d (J := J) m g t (bathField σ) ψ e-v • P) _
      rw [← smul_sub]
      exact (hblk σ).smul v)
  apply h.mono
  rw [← Finset.sum_mul,show (∑ _ : BathBasis O m,‖v‖)=1 from uniformBathMass_norm_sum (O := O) m,one_mul]

section canonical
variable {n : ℕ} (S : ScramblingLargestCut n)
variable [Nonempty R]

local instance (priority := high) {A B : Type*} : DecidableEq (A⊕B) :=
  fun a b => Classical.propDecidable (a=b)

theorem commonFinalTrace_to_uniform (m : ℕ) [NeZero m] (hdm : d=2*m) (hn : 8≤n)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hsize : (4*γ*T)^2≤(n:ℝ))
    (ψ : ComplexUnitSphere (R×Site d)) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    let W := commonReservoirCutOutput d S m (collectiveScale γ n) t (sphereCoordinates _ ψ)
    dualTraceNorm (haarOutputCut W ξ-physicalCutUniform d (O := ScramblingVisibleBath S)
      (U := ScramblingVisibleHubs S d) m (sphereCoordinates _ ψ)) ≤
        commonFinalTrace d S m (collectiveScale γ n) t ψ ξ+uniformCutError d γ T := by
  dsimp only
  let g := collectiveScale γ n
  let a := sphereCoordinates (R×Site d) ψ
  let W := commonReservoirCutOutput d S m g t a
  let P := haarOutputCut W ξ
  let Q := traceOutRight (averageIsometryOutput W)
  let C := physicalCutUniform d (O := ScramblingVisibleBath S) (U := ScramblingVisibleHubs S d) m a
  have hcard : n≤4*Fintype.card (ScramblingHiddenBath S) := by
    have ha := (scrambling_cut_site_counts S).1
    have hb := scrambling_cut_hub_bath_sum S
    omega
  have hcast : (n:ℝ)≤4*(Fintype.card (ScramblingHiddenBath S):ℝ) := by exact_mod_cast hcard
  have h := physicalObservedCut_to_uniform_traceBound d (O := ScramblingVisibleBath S)
    (J := ScramblingHiddenBath S) m n hdm (by omega) hγ hT ht₀ ht₁ hsize
      (show (1/4:ℝ)*(n:ℝ)≤(Fintype.card (ScramblingHiddenBath S):ℝ) by linarith)
      a (sphereCoordinates_size _ ψ).le (scramblingHubPartition S d)
  have he : Q=physicalObservedCut d (O := ScramblingVisibleBath S) (J := ScramblingHiddenBath S)
      m g t a (scramblingHubPartition S d) := by
    have hh := congrArg (fun M => traceOutRight (averageIsometryOutput M))
      (commonReservoirCutOutput_relabel d S m g t a)
    change traceOutRight (averageIsometryOutput (W.submatrix id
      (reservoirRelabel d m (scramblingSpectatorPartition S)))) =
        traceOutRight (averageIsometryOutput
          (physicalCutReservoirOutput d m g t a (scramblingHubPartition S d))) at hh
    rw [averageIsometryOutput_col_relabel,physicalCut_average_traceOutRight] at hh
    exact hh
  have hC : dualTraceNorm (Q-C)≤uniformCutError d γ T := by
    rw [he]
    exact (dualTraceNorm_le_iff _ _).mpr h
  change dualTraceNorm (P-C) ≤ dualTraceNorm (P-Q)+uniformCutError d γ T
  rw [show P-C=(P-Q)+(Q-C) by abel]
  exact (dualTraceNorm_add_le _ _).trans (add_le_add_right hC _)

end canonical

#print axioms physicalObservedCut_to_uniform_traceBound
#print axioms commonFinalTrace_to_uniform

end
end FastScramblers
