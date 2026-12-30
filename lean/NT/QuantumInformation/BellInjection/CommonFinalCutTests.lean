import NT.QuantumInformation.BellInjection.CommonReservoirCuts
import NT.QuantumInformation.BellInjection.HaarSphereVariance

open Finset Matrix MeasureTheory ProbabilityTheory Set Metric
open scoped Classical BigOperators ENNReal NNReal Matrix
namespace FastScramblers
noncomputable section

set_option maxHeartbeats 1800000

variable (d : ℕ) [NeZero d] {n : ℕ} (S : ScramblingLargestCut n)
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

local instance (priority := high) {U V : Type*} : DecidableEq (U⊕V) :=
  fun a b => Classical.propDecidable (a=b)

def scramblingTraceBudget (γ T : ℝ) : ℝ :=
  Real.sqrt ((1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4)))/(d:ℝ))

def scramblingEntropyBudget (γ T : ℝ) : ℝ :=
  Real.log ((1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4)))*(1+1/(d:ℝ)^2))

def commonFinalTrace (m : ℕ) [NeZero m] (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  dualTraceNorm (haarCutDelta
    (commonReservoirCutOutput d S m g t (sphereCoordinates _ ψ)) ξ)

def commonFinalEntropy (m : ℕ) [NeZero m] (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  vonNeumannEntropy (haarOutputCut
    (commonReservoirEntropyOutput d S m g t (sphereCoordinates _ ψ)) ξ)

def commonFinalEntropyDeficit (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : ComplexUnitSphere (R×Site d)) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  (n/2:ℕ)*Real.log (d:ℝ)-commonFinalEntropy d S m g t ψ ξ

theorem globalReservoirBasis_card (m : ℕ) (hdm : d=2*m) :
    Fintype.card (GlobalReservoirBasis d m n)=d^(n+1) := by
  have hB : Fintype.card (BathBasis (Fin n) m)=d^n := by
    rw [canonicalBathBasis_card,← hdm,Fintype.card_fin]
  change Fintype.card (Site d×BathBasis (Fin n) m)=_
  rw [Fintype.card_prod,hB,ZMod.card,pow_succ,mul_comm]

theorem commonReservoirCutOutput_gram (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) :
    (commonReservoirCutOutput d S m g t ψ)ᴴ*commonReservoirCutOutput d S m g t ψ=1 := by
  rw [commonReservoirCutOutput,rowReindex_gram]
  exact pureReservoirOutput_gram d (J := Fin n) m g t ψ hψ

theorem commonReservoirEntropyOutput_gram (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) :
    (commonReservoirEntropyOutput d S m g t ψ)ᴴ*commonReservoirEntropyOutput d S m g t ψ=1 := by
  rw [commonReservoirEntropyOutput,rowReindex_gram]
  exact commonReservoirCutOutput_gram d S m g t ψ hψ

lemma scrambling_cut_hub_bath_sum :
    Fintype.card (ScramblingVisibleBath S)+S.1.toLeft.card=n/2 := by
  have h := (scrambling_largest_cut_split n S).1
  simpa only [ScramblingVisibleBath,Fintype.card_coe,add_comm] using h

lemma scrambling_cut_hubs_sum :
    S.1.toLeft.card+(S.1.toLeftᶜ : Finset (Fin 2)).card=2 := by
  simpa only [Fintype.card_coe] using (scrambling_cut_site_counts S).2.1

theorem commonFinalTrace_mean (m : ℕ) [NeZero m] (hdm : d=2*m) (hn : 8≤n) (heven : Even n)
    (hR : Fintype.card R=d) {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hsize : (4*γ*T)^2≤(n:ℝ)) (ψ : ComplexUnitSphere (R×Site d)) :
    (∫ ξ,commonFinalTrace d S m (collectiveScale γ n) t ψ ξ
      ∂complexHaarInput (GlobalReservoirBasis d m n)) ≤ scramblingTraceBudget d γ T := by
  let O := ScramblingVisibleBath S
  let J := ScramblingHiddenBath S
  let U := ScramblingVisibleHubs S d
  let V := ScramblingHiddenHubs S d
  let e := scramblingHubPartition S d
  let k := S.1.toLeft.card
  let l := (S.1.toLeftᶜ : Finset (Fin 2)).card
  let W := physicalCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t (sphereCoordinates _ ψ) e
  have hS : 2*(Fintype.card O+k)=n := by
    change 2*(Fintype.card (ScramblingVisibleBath S)+S.1.toLeft.card)=n
    rw [scrambling_cut_hub_bath_sum S]
    obtain ⟨a,ha⟩ := heven
    omega
  unfold commonFinalTrace
  simp_rw [commonReservoir_trace_test_relabel]
  have he := (reservoirCutSphereReindex_Haar d S m).integral_comp
    ((reservoirCutSphereReindex_Haar d S m).measurable.measurableEmbedding
      (reservoirCutSphereReindex d S m).injective)
    (fun ξ => dualTraceNorm (haarCutDelta W ξ))
  have hi := physicalHaar_largest_cut_expected_trace_distance d (O := O) (J := J) m n k l hdm hn
    (scrambling_cut_site_counts S).1 hS (scrambling_cut_hubs_sum S) hR
    (scrambling_cut_hub_cardinalities S d).1 (scrambling_cut_hub_cardinalities S d).2
    hγ hT ht₀ ht₁ hsize (sphereCoordinates _ ψ) (sphereCoordinates_size _ ψ) e
  exact he.le.trans (hi.1.trans hi.2)

theorem commonFinalEntropyDeficit_mean (m : ℕ) [NeZero m] (hdm : d=2*m) (hn : 8≤n) (heven : Even n)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hsize : (4*γ*T)^2≤(n:ℝ)) (ψ : ComplexUnitSphere (R×Site d)) :
    (∫ ξ,commonFinalEntropyDeficit d S m (collectiveScale γ n) t ψ ξ
      ∂complexHaarInput (GlobalReservoirBasis d m n)) ≤ scramblingEntropyBudget d γ T := by
  let O := ScramblingVisibleBath S
  let J := ScramblingHiddenBath S
  let e := scramblingHubPartition S d
  let k := S.1.toLeft.card
  let l := (S.1.toLeftᶜ : Finset (Fin 2)).card
  let W := physicalEntropyCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t (sphereCoordinates _ ψ) e
  have hS : 2*(Fintype.card O+k)=n := by
    change 2*(Fintype.card (ScramblingVisibleBath S)+S.1.toLeft.card)=n
    rw [scrambling_cut_hub_bath_sum S]
    obtain ⟨a,ha⟩ := heven
    omega
  unfold commonFinalEntropyDeficit commonFinalEntropy
  simp_rw [commonReservoir_entropy_test_relabel]
  have he := (reservoirCutSphereReindex_Haar d S m).integral_comp
    ((reservoirCutSphereReindex_Haar d S m).measurable.measurableEmbedding
      (reservoirCutSphereReindex d S m).injective)
    (fun ξ => (n/2:ℕ)*Real.log (d:ℝ)-vonNeumannEntropy (haarOutputCut W ξ))
  have hi := physicalHaar_largest_cut_expected_entropyDeficit d (O := O) (J := J) m n k l hdm hn
    (scrambling_cut_site_counts S).1 hS (scrambling_cut_hubs_sum S)
    (scrambling_cut_hub_cardinalities S d).1 (scrambling_cut_hub_cardinalities S d).2
    hγ hT ht₀ ht₁ hsize (sphereCoordinates _ ψ) (sphereCoordinates_size _ ψ) e
  change _ ≤ scramblingEntropyBudget d γ T at hi
  have hcard : Fintype.card O+k=n/2 := scrambling_cut_hub_bath_sum S
  rw [hcard] at hi
  exact he.le.trans hi

theorem commonFinalTrace_parameter_bound (m : ℕ) [NeZero m]
    (g t s : ℝ) (ψ φ : ComplexUnitSphere (R×Site d)) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    |commonFinalTrace d S m g t ψ ξ-commonFinalTrace d S m g s φ ξ|≤
      4*(dist ψ φ+|g| *(n:ℝ)*|t-s|) := by
  unfold commonFinalTrace
  simp_rw [commonReservoir_trace_test_relabel]
  have h := physicalHaar_trace_observable_input_time_bound d m g t s
    (sphereCoordinates _ ψ) (sphereCoordinates _ φ) (sphereCoordinates_size _ ψ) (sphereCoordinates_size _ φ)
    (scramblingHubPartition S d) (reservoirCutSphereReindex d S m ξ)
  rw [sphereCoordinates_size_sub] at h
  unfold physicalPropagatorTimeConstant at h
  rw [Fintype.card_sum,(scrambling_cut_site_counts S).1] at h
  exact h

theorem commonFinalEntropyDeficit_parameter_bound (m : ℕ) [NeZero m] (hdm : d=2*m)
    (g t s : ℝ) (ψ φ : ComplexUnitSphere (R×Site d)) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    |commonFinalEntropyDeficit d S m g t ψ ξ-commonFinalEntropyDeficit d S m g s φ ξ|≤
      20*(1+(n/2:ℕ)*Real.log (d:ℝ))*(dist ψ φ+|g| *(n:ℝ)*|t-s|) := by
  unfold commonFinalEntropyDeficit commonFinalEntropy
  simp_rw [commonReservoir_entropy_test_relabel]
  have h := physicalHaar_entropy_observable_input_time_bound d m g t s
    (sphereCoordinates _ ψ) (sphereCoordinates _ φ) (sphereCoordinates_size _ ψ) (sphereCoordinates_size _ φ)
    (scramblingHubPartition S d) (reservoirCutSphereReindex d S m ξ)
  rw [sphereCoordinates_size_sub] at h
  unfold physicalPropagatorTimeConstant entropyCutLipschitzConstant at h
  have hcard : Fintype.card (PhysicalCutNoRefIndex (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m)
      = d^(n/2) := by
    exact (card_physicalCutNoRefIndex d (O := ScramblingVisibleBath S) m S.1.toLeft.card hdm
      (scrambling_cut_hub_cardinalities S d).1).trans (congrArg (fun k => d^k) (scrambling_cut_hub_bath_sum S))
  have hL : (entropyCutLipschitzConstant
      (PhysicalCutNoRefIndex (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m):ℝ) =
      20*(1+(n/2:ℕ)*Real.log (d:ℝ)) := by
    change 20*(1+Real.log (Fintype.card (PhysicalCutNoRefIndex
      (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m):ℝ))=_
    rw [hcard,Nat.cast_pow,Real.log_pow]
  rw [Fintype.card_sum,(scrambling_cut_site_counts S).1] at h
  have hg := h
  change |vonNeumannEntropy (haarOutputCut _ _)-vonNeumannEntropy (haarOutputCut _ _)| ≤
    (entropyCutLipschitzConstant
      (PhysicalCutNoRefIndex (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m):ℝ) *
        (dist ψ φ+|g| *(n:ℝ)*|t-s|) at hg
  rw [hL] at hg
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact hg

#print axioms commonFinalTrace_mean
#print axioms commonFinalEntropyDeficit_mean
#print axioms commonFinalTrace_parameter_bound
#print axioms commonFinalEntropyDeficit_parameter_bound

end
end FastScramblers
