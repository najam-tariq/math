import NT.QuantumInformation.BellInjection.ReservoirParameterNets
import NT.QuantumInformation.BellInjection.PhysicalHaarEntropy
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Logic.Equiv.Fin.Basic

open Finset Matrix Set Metric
open scoped Classical BigOperators NNReal
namespace FastScramblers
noncomputable section

/-- Partition an actual finite site set into a chosen subset and its
complement. Both inclusions are the original site labels. -/
def finset_partition_equiv {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) :
    (↥S ⊕ ↥(Sᶜ : Finset I)) ≃ I :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans
    (Equiv.sumCompl (fun i => i∈S))

@[simp] lemma finset_partition_equiv_left {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (x : S) : finset_partition_equiv S (Sum.inl x)=x.1 := rfl

@[simp] lemma finset_partition_equiv_right {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (x : ↥(Sᶜ : Finset I)) : finset_partition_equiv S (Sum.inr x)=x.1 := rfl

variable {n : ℕ} (S : ScramblingLargestCut n)

abbrev ScramblingVisibleBath := ↥S.1.toRight
abbrev ScramblingHiddenBath := ↥(S.1.toRightᶜ : Finset (Fin n))

abbrev ScramblingVisibleHubs (d : ℕ) := ↥S.1.toLeft → Site d
abbrev ScramblingHiddenHubs (d : ℕ) := ↥(S.1.toLeftᶜ : Finset (Fin 2)) → Site d

def scramblingSpectatorPartition : (ScramblingVisibleBath S ⊕ ScramblingHiddenBath S) ≃ Fin n :=
  finset_partition_equiv S.1.toRight

/-- The cut chooses literal hub coordinates (zero, one, or both), and
never substitutes an arbitrary tensor re-factorization. -/
def scramblingHubPartition (d : ℕ) :
    ScramblingVisibleHubs S d × ScramblingHiddenHubs S d ≃ Hubs d :=
  ((Equiv.sumArrowEquivProdArrow _ _ (Site d)).symm.trans
    ((finset_partition_equiv S.1.toLeft).arrowCongr (Equiv.refl (Site d)))).trans
    (piFinTwoEquiv (fun _ => Site d))

theorem scrambling_cut_site_counts :
    Fintype.card (ScramblingVisibleBath S)+Fintype.card (ScramblingHiddenBath S)=n ∧
    Fintype.card ↥S.1.toLeft+Fintype.card ↥(S.1.toLeftᶜ : Finset (Fin 2))=2 ∧
    2*(Fintype.card (ScramblingVisibleBath S)+Fintype.card ↥S.1.toLeft)=n-n%2 := by
  have hb := Fintype.card_congr (scramblingSpectatorPartition S)
  have hh := Fintype.card_congr (finset_partition_equiv S.1.toLeft)
  rw [Fintype.card_sum,Fintype.card_fin] at hb hh
  refine ⟨hb,hh,?_⟩
  have hs := (scrambling_largest_cut_split n S).1
  have he : Fintype.card (ScramblingVisibleBath S)+Fintype.card ↥S.1.toLeft = n/2 := by
    simp only [ScramblingVisibleBath,Fintype.card_coe]
    omega
  rw [he]
  omega

theorem scrambling_cut_hub_cardinalities (d : ℕ) [NeZero d] :
    Fintype.card (ScramblingVisibleHubs S d)=d^(S.1.toLeft.card) ∧
      Fintype.card (ScramblingHiddenHubs S d)=d^((S.1.toLeftᶜ : Finset (Fin 2)).card) := by
  change Fintype.card (↥S.1.toLeft → ZMod d)=_ ∧
    Fintype.card (↥(S.1.toLeftᶜ : Finset (Fin 2)) → ZMod d)=_
  simp only [Fintype.card_fun,Fintype.card_coe,ZMod.card,and_self]

/-- The reservoir Hilbert dimension is the same (d^{n+1}) for
every cut, including either possible hub split. -/
theorem scrambling_cut_reservoir_card (d m : ℕ) [NeZero d] (hdm : d=2*m) :
    Fintype.card (ReservoirBasis d (ScramblingVisibleBath S ⊕ ScramblingHiddenBath S) m) =
      d^(n+1) := by
  have hB : Fintype.card (BathBasis (ScramblingVisibleBath S ⊕ ScramblingHiddenBath S) m)=d^n := by
    unfold BathBasis
    rw [Fintype.card_fun,bathSite_card,← hdm,Fintype.card_sum,(scrambling_cut_site_counts S).1]
  change Fintype.card (Site d×BathBasis (ScramblingVisibleBath S ⊕ ScramblingHiddenBath S) m)=_
  rw [Fintype.card_prod,hB,ZMod.card,pow_succ,mul_comm]

theorem exists_reference_site_net (d : ℕ) [NeZero d] {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (hR : Fintype.card R=d) {ε : ℝ≥0} (hε : 0<ε) :
    ∃ N : Finset (ComplexUnitSphere (R×Site d)),(∀ x,∃ y∈N,dist x y≤(ε:ℝ)) ∧
      (N.card:ℝ)≤(1+2/(ε:ℝ))^(2*d^2) := by
  obtain ⟨N,hN,hcard⟩ := exists_complex_input_net (I := R×Site d) hε
  refine ⟨N,hN,?_⟩
  rwa [Fintype.card_prod,hR,ZMod.card,← pow_two] at hcard

#print axioms scrambling_cut_site_counts
#print axioms scrambling_cut_hub_cardinalities
#print axioms scrambling_cut_reservoir_card
#print axioms exists_reference_site_net

end
end FastScramblers
