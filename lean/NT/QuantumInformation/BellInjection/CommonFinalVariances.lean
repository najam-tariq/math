import NT.QuantumInformation.BellInjection.CommonFinalCutTests
import NT.QuantumInformation.BellInjection.ReservoirObservableVariance

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped Classical ENNReal NNReal
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d] {n : ℕ} (S : ScramblingLargestCut n)
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

local instance (priority := high) {U V : Type*} : DecidableEq (U⊕V) :=
  fun a b => Classical.propDecidable (a=b)

theorem commonFinalTrace_lipschitz (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) : LipschitzWith 2 (commonFinalTrace d S m g t ψ) :=
  haarCutDelta_traceNorm_lipschitz _
    (commonReservoirCutOutput_gram d S m g t _ (sphereCoordinates_size _ ψ))

theorem commonFinalEntropy_lipschitz (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) :
    LipschitzWith (entropyCutLipschitzConstant
      (PhysicalCutNoRefIndex (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m))
      (commonFinalEntropy d S m g t ψ) :=
  haarCutEntropy_lipschitz _
    (commonReservoirEntropyOutput_gram d S m g t _ (sphereCoordinates_size _ ψ))

theorem commonFinalTrace_variance (m : ℕ) [NeZero m] (hdm : d=2*m) (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) :
    evariance (commonFinalTrace d S m g t ψ) (complexHaarInput (GlobalReservoirBasis d m n)) ≤
      ENNReal.ofReal (reservoirVarianceCap d n) := by
  have h := (complexHaar_cut_observables_evariance _
    (commonReservoirCutOutput_gram d S m g t _ (sphereCoordinates_size _ ψ))).1
  rw [globalReservoirBasis_card d (n := n) m hdm] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (reservoirTraceVariance_le_cap d n (Nat.pos_of_ne_zero (NeZero.ne d))))

theorem commonFinalEntropyDeficit_variance (m : ℕ) [NeZero m] (hdm : d=2*m) (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) :
    evariance (commonFinalEntropyDeficit d S m g t ψ) (complexHaarInput (GlobalReservoirBasis d m n)) ≤
      ENNReal.ofReal (reservoirVarianceCap d n) := by
  have hLp := memLp_two_Haar_lipschitz (commonFinalEntropy_lipschitz d S m g t ψ)
  unfold commonFinalEntropyDeficit
  rw [evariance_const_sub_memLp hLp]
  have h := (complexHaar_cut_observables_evariance _
    (commonReservoirEntropyOutput_gram d S m g t _ (sphereCoordinates_size _ ψ))).2
  have hcard : Fintype.card (PhysicalCutNoRefIndex (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m)
      = d^(n/2) := by
    exact (card_physicalCutNoRefIndex d (O := ScramblingVisibleBath S) m S.1.toLeft.card hdm
      (scrambling_cut_hub_cardinalities S d).1).trans (congrArg (fun k => d^k) (scrambling_cut_hub_bath_sum S))
  rw [globalReservoirBasis_card d (n := n) m hdm,hcard] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (reservoirEntropyVariance_le_cap d n (n/2) (Nat.pos_of_ne_zero (NeZero.ne d)) (by omega)))

end
end FastScramblers
