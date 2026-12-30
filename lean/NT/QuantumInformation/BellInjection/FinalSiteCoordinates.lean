import NT.QuantumInformation.BellInjection.CommonReservoirCuts
import NT.QuantumInformation.BellInjection.NestedSiteTrace

open Finset Matrix Set
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {n : ℕ}

def observedLabelEquiv (S : Finset (ScramblingSites n)) : (↥S.toLeft⊕↥S.toRight) ≃ ↥S where
  toFun
    | Sum.inl i => ⟨Sum.inl i.1,Finset.mem_toLeft.mp i.2⟩
    | Sum.inr j => ⟨Sum.inr j.1,Finset.mem_toRight.mp j.2⟩
  invFun
    | ⟨Sum.inl i,hi⟩ => Sum.inl ⟨i,Finset.mem_toLeft.mpr hi⟩
    | ⟨Sum.inr j,hj⟩ => Sum.inr ⟨j,Finset.mem_toRight.mpr hj⟩
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨i|j,h⟩ <;> rfl

def hiddenLabelEquiv (S : Finset (ScramblingSites n)) :
    (↥(S.toLeftᶜ : Finset (Fin 2))⊕↥(S.toRightᶜ : Finset (Fin n))) ≃ ↥(Sᶜ : Finset (ScramblingSites n)) where
  toFun
    | Sum.inl i => ⟨Sum.inl i.1,Finset.mem_compl.mpr (fun hi =>
        (Finset.mem_compl.mp i.2) (Finset.mem_toLeft.mpr hi))⟩
    | Sum.inr j => ⟨Sum.inr j.1,Finset.mem_compl.mpr (fun hj =>
        (Finset.mem_compl.mp j.2) (Finset.mem_toRight.mpr hj))⟩
  invFun
    | ⟨Sum.inl i,hi⟩ => Sum.inl ⟨i,Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp hi) (Finset.mem_toLeft.mp h))⟩
    | ⟨Sum.inr j,hj⟩ => Sum.inr ⟨j,Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp hj) (Finset.mem_toRight.mp h))⟩
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨i|j,h⟩ <;> rfl

variable (d : ℕ) [NeZero d] (m : ℕ) (hdm : d=2*m)

def physicalBathAlphabet : BathSite m ≃ Site d :=
  Fintype.equivOfCardEq (by rw [bathSite_card,ZMod.card,hdm])

/-- Actual two hub labels and the actual n spectator labels, expressed
as a tensor of d-level site alphabets. -/
def physicalSiteArray : PhysicalBasis d (Fin n) m ≃ (ScramblingSites n → Site d) :=
  ((piFinTwoEquiv (fun _ => Site d)).symm.prodCongr
    ((Equiv.refl _).arrowCongr (physicalBathAlphabet d m hdm))).trans
      (gatherSites (Equiv.refl (ScramblingSites n)) (Site d))

def referencePhysicalSiteArray (R : Type*) :
    ReferencedPhysical R d (Fin n) m ≃ R×(ScramblingSites n → Site d) :=
  (Equiv.refl R).prodCongr (physicalSiteArray d m hdm)

variable (S : ScramblingLargestCut n)

def visibleSitesEquiv :
    (ScramblingVisibleHubs S d×BathBasis (ScramblingVisibleBath S) m) ≃ CutSitesBasis (Site d) S.1 :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).arrowCongr (physicalBathAlphabet d m hdm))).trans
    (gatherSites (observedLabelEquiv S.1) (Site d))

def hiddenSitesEquiv :
    (ScramblingHiddenHubs S d×BathBasis (ScramblingHiddenBath S) m) ≃ CutSitesBasis (Site d) S.1ᶜ :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).arrowCongr (physicalBathAlphabet d m hdm))).trans
    (gatherSites (hiddenLabelEquiv S.1) (Site d))

def visibleReferenceSitesEquiv (R : Type*) :
    PhysicalCutIndex R (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m ≃
      R×CutSitesBasis (Site d) S.1 :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl R).prodCongr (visibleSitesEquiv d m hdm S))

/-- The previously selected largest-cut coordinate layout agrees with
the literal physical-site partition, including the reference factor.
Every equality is checked at the corresponding named hub or bath site. -/
theorem largestCut_site_layout (R : Type*)
    (x : PhysicalCutIndex R (ScramblingVisibleHubs S d) (ScramblingVisibleBath S) m ×
      PhysicalComplementIndex (ScramblingHiddenHubs S d) (ScramblingHiddenBath S) m) :
    referencePhysicalSiteArray d m hdm R (cutReferenceOutputEquiv d S m x) =
      referenceSiteCutEquiv R S.1 (Site d)
        (((visibleReferenceSitesEquiv d m hdm S R).prodCongr (hiddenSitesEquiv d m hdm S)) x) := by
  rcases x with ⟨⟨⟨r,u⟩,σ⟩,⟨v,τ⟩⟩
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  let a := visibleSitesEquiv d m hdm S (u,σ)
  let b := hiddenSitesEquiv d m hdm S (v,τ)
  cases i with
  | inl j =>
    change (piFinTwoEquiv (fun _ => Site d)).symm (scramblingHubPartition S d (u,v)) j =
      siteCutEquiv S.1 (Site d) (a,b) (Sum.inl j)
    unfold scramblingHubPartition
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    change gatherSites (finset_partition_equiv S.1.toLeft) (Site d) (u,v) j =
      siteCutEquiv S.1 (Site d) (a,b) (Sum.inl j)
    by_cases hj : j∈S.1.toLeft
    · rw [siteCutEquiv_at_left S.1 a b _ (Finset.mem_toLeft.mp hj)]
      exact (gatherSites_left (finset_partition_equiv S.1.toLeft) u v ⟨j,hj⟩).trans
        (gatherSites_left (observedLabelEquiv S.1) u
          (fun k => physicalBathAlphabet d m hdm (σ k)) ⟨j,hj⟩).symm
    · have hc : j∈S.1.toLeftᶜ := Finset.mem_compl.mpr hj
      rw [siteCutEquiv_at_right S.1 a b _ (Finset.mem_compl.mpr (fun h => hj (Finset.mem_toLeft.mpr h)))]
      exact (gatherSites_right (finset_partition_equiv S.1.toLeft) u v ⟨j,hc⟩).trans
        (gatherSites_left (hiddenLabelEquiv S.1) v
          (fun k => physicalBathAlphabet d m hdm (τ k)) ⟨j,hc⟩).symm
  | inr j =>
    change physicalBathAlphabet d m hdm
        (Sum.elim σ τ ((scramblingSpectatorPartition S).symm j)) =
      siteCutEquiv S.1 (Site d) (a,b) (Sum.inr j)
    by_cases hj : j∈S.1.toRight
    · have he : (scramblingSpectatorPartition S).symm j=Sum.inl ⟨j,hj⟩ :=
        (scramblingSpectatorPartition S).symm_apply_eq.mpr rfl
      rw [he,siteCutEquiv_at_left S.1 a b _ (Finset.mem_toRight.mp hj)]
      exact (gatherSites_right (observedLabelEquiv S.1) u
        (fun k => physicalBathAlphabet d m hdm (σ k)) ⟨j,hj⟩).symm
    · have hc : j∈S.1.toRightᶜ := Finset.mem_compl.mpr hj
      have he : (scramblingSpectatorPartition S).symm j=Sum.inr ⟨j,hc⟩ :=
        (scramblingSpectatorPartition S).symm_apply_eq.mpr rfl
      rw [he,siteCutEquiv_at_right S.1 a b _ (Finset.mem_compl.mpr (fun h => hj (Finset.mem_toRight.mpr h)))]
      exact (gatherSites_right (hiddenLabelEquiv S.1) v
        (fun k => physicalBathAlphabet d m hdm (τ k)) ⟨j,hc⟩).symm

#print axioms largestCut_site_layout

end
end FastScramblers
