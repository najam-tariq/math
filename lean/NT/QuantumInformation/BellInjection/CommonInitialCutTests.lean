import NT.QuantumInformation.BellInjection.CommonReservoirCuts
import NT.QuantumInformation.BellInjection.ReservoirGridSelection
import NT.QuantumInformation.BellInjection.InitialHaarEstimates
import NT.QuantumInformation.BellInjection.ReservoirObservableVariance

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d] {n : ℕ} (S : ScramblingInitialLargestCut n)

abbrev InitialObservedBasis := ↥S.1 → Site d
abbrev InitialUnobservedBasis := ↥(S.1ᶜ : Finset (Fin (n+1))) → Site d

/-- Identify the original reservoir basis with its n+1 physical
sites: the hub has index zero, and the remaining factors are the
spectators. The dimension equality just identifies two alphabets at
each spectator, with no extra local degree of freedom. -/
def globalReservoirSiteBasis (m : ℕ) (hdm : d=2*m) :
    GlobalReservoirBasis d m n ≃ (Fin (n+1) → Site d) := by
  let e : BathSite m ≃ Site d :=
    Fintype.equivOfCardEq (by rw [bathSite_card,ZMod.card,hdm])
  let p : Site d × (Fin n → BathSite m) ≃ (Fin 1 → Site d) × (Fin n → Site d) :=
    (Equiv.funUnique (Fin 1) (Site d)).symm.prodCongr ((Equiv.refl _).arrowCongr e)
  let q : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  exact p.trans ((Equiv.sumArrowEquivProdArrow _ _ (Site d)).symm.trans
    (q.arrowCongr (Equiv.refl _)))

def initialReservoirCutBasis (m : ℕ) (hdm : d=2*m) :
    InitialObservedBasis d S × InitialUnobservedBasis d S ≃ GlobalReservoirBasis d m n :=
  ((Equiv.sumArrowEquivProdArrow _ _ (Site d)).symm.trans
    ((finset_partition_equiv S.1).arrowCongr (Equiv.refl _))).trans
    (globalReservoirSiteBasis d (n := n) m hdm).symm

def initialReservoirCutSphere (m : ℕ) (hdm : d=2*m) :
    ComplexUnitSphere (GlobalReservoirBasis d m n) ≃
      ComplexUnitSphere (InitialObservedBasis d S×InitialUnobservedBasis d S) :=
  complexSphereReindex (initialReservoirCutBasis d S m hdm).symm

theorem initialReservoirCutSphere_Haar (m : ℕ) [NeZero m] (hdm : d=2*m) :
    MeasurePreserving (initialReservoirCutSphere d S m hdm)
      (complexHaarInput (GlobalReservoirBasis d m n))
      (complexHaarInput (InitialObservedBasis d S×InitialUnobservedBasis d S)) :=
  complexSphereReindex_Haar _

theorem initialReservoirCut_cards :
    Fintype.card (InitialObservedBasis d S)=d^(n/2) ∧
      Fintype.card (InitialUnobservedBasis d S)=d^(n+1-n/2) := by
  have he := Fintype.card_congr (finset_partition_equiv S.1)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at he
  have hc : (S.1ᶜ : Finset (Fin (n+1))).card=n+1-n/2 := by
    have hh := S.2
    omega
  change Fintype.card (↥S.1→ZMod d)=_ ∧ Fintype.card (↥(S.1ᶜ : Finset (Fin (n+1)))→ZMod d)=_
  simp only [Fintype.card_fun,Fintype.card_coe,ZMod.card,S.2,hc,and_self]

def commonInitialTrace (m : ℕ) (hdm : d=2*m)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  dualTraceNorm (haarCutDelta (initialHaarIdentity (InitialObservedBasis d S) (InitialUnobservedBasis d S))
    (initialReservoirCutSphere d S m hdm ξ))

def commonInitialEntropyDeficit (m : ℕ) (hdm : d=2*m)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : ℝ :=
  (n/2:ℕ)*Real.log (d:ℝ)-
    vonNeumannEntropy (haarOutputCut (initialHaarIdentity (InitialObservedBasis d S) (InitialUnobservedBasis d S))
      (initialReservoirCutSphere d S m hdm ξ))

/-- Both initial expectations apply to the same Haar reservoir that
will be sampled for the subsequent dynamics. -/
theorem commonInitial_means (m : ℕ) [NeZero m] (hdm : d=2*m) :
    (∫ ξ,commonInitialTrace d S m hdm ξ ∂complexHaarInput (GlobalReservoirBasis d m n)) ≤
        Real.sqrt (1/(d:ℝ)) ∧
    (∫ ξ,commonInitialEntropyDeficit d S m hdm ξ
      ∂complexHaarInput (GlobalReservoirBasis d m n)) ≤ Real.log (1+1/(d:ℝ)) := by
  let A := InitialObservedBasis d S
  let B := InitialUnobservedBasis d S
  let W := initialHaarIdentity A B
  have hs : 2*(n/2)≤n := by omega
  have hcard := initialReservoirCut_cards d S
  have h := initialHaar_expected_trace_and_entropy_sites (A := A) (B := B) d n (n/2)
    (Nat.pos_of_ne_zero (NeZero.ne d)) hs hcard.1 hcard.2
  have hpres := initialReservoirCutSphere_Haar d S m hdm
  have hemp := hpres.measurable.measurableEmbedding (initialReservoirCutSphere d S m hdm).injective
  constructor
  · unfold commonInitialTrace
    exact (hpres.integral_comp hemp (fun ξ => dualTraceNorm (haarCutDelta W ξ))).le.trans h.1
  · unfold commonInitialEntropyDeficit
    have he := hpres.integral_comp hemp
      (fun ξ => (n/2:ℕ)*Real.log (d:ℝ)-vonNeumannEntropy (haarOutputCut W ξ))
    have h' := h.2
    rw [hcard.1,Nat.cast_pow,Real.log_pow] at h'
    exact he.le.trans h'

theorem commonInitial_measurable (m : ℕ) [NeZero m] (hdm : d=2*m) :
    Measurable (commonInitialTrace d S m hdm) ∧ Measurable (commonInitialEntropyDeficit d S m hdm) := by
  let A := InitialObservedBasis d S
  let B := InitialUnobservedBasis d S
  let W := initialHaarIdentity A B
  have hw : Wᴴ*W=1 := initialHaar_gram
  have hpres := initialReservoirCutSphere_Haar d S m hdm
  exact ⟨(haarCutDelta_traceNorm_lipschitz W hw).continuous.measurable.comp hpres.measurable,
    measurable_const.sub ((haarCutEntropy_lipschitz W hw).continuous.measurable.comp hpres.measurable)⟩

theorem commonInitial_variances (m : ℕ) [NeZero m] (hdm : d=2*m) :
    evariance (commonInitialTrace d S m hdm) (complexHaarInput (GlobalReservoirBasis d m n)) ≤
      ENNReal.ofReal (reservoirVarianceCap d n) ∧
    evariance (commonInitialEntropyDeficit d S m hdm)
      (complexHaarInput (GlobalReservoirBasis d m n)) ≤ ENNReal.ofReal (reservoirVarianceCap d n) := by
  let A := InitialObservedBasis d S
  let B := InitialUnobservedBasis d S
  let W := initialHaarIdentity A B
  have hw : Wᴴ*W=1 := initialHaar_gram
  have h := complexHaar_cut_observables_evariance W hw
  have hpres := initialReservoirCutSphere_Haar d S m hdm
  have hcard := initialReservoirCut_cards d S
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hAB : Fintype.card (A×B)=d^(n+1) := by
    rw [Fintype.card_prod]
    change Fintype.card (InitialObservedBasis d S)*Fintype.card (InitialUnobservedBasis d S)=_
    rw [hcard.1,hcard.2,← pow_add]
    congr 1
    omega
  constructor
  · unfold commonInitialTrace
    have hm := memLp_two_Haar_lipschitz (haarCutDelta_traceNorm_lipschitz W hw)
    exact (hpres.evariance_comp_memLp hm).le.trans (h.1.trans (by
      rw [hAB]; exact ENNReal.ofReal_le_ofReal (reservoirTraceVariance_le_cap d n hd)))
  · unfold commonInitialEntropyDeficit
    let f := fun ξ => vonNeumannEntropy (haarOutputCut W ξ)
    have hm := memLp_two_Haar_lipschitz (haarCutEntropy_lipschitz W hw)
    have hg : MemLp (f ∘ initialReservoirCutSphere d S m hdm) 2
        (complexHaarInput (GlobalReservoirBasis d m n)) := hm.comp_measurePreserving hpres
    change evariance (fun x => (n/2:ℕ)*Real.log (d:ℝ)-
      (f ∘ initialReservoirCutSphere d S m hdm) x) _ ≤ _
    rw [evariance_const_sub_memLp hg,hpres.evariance_comp_memLp (f := f) hm]
    refine h.2.trans ?_
    rw [hAB]
    change ENNReal.ofReal (64000*(1+Real.log (Fintype.card (InitialObservedBasis d S):ℝ))^2/
      ((d^(n+1):ℕ):ℝ)) ≤ _
    rw [hcard.1]
    exact ENNReal.ofReal_le_ofReal (reservoirEntropyVariance_le_cap d n (n/2) hd (by omega))

#print axioms commonInitial_means
#print axioms commonInitial_variances

end
end FastScramblers
