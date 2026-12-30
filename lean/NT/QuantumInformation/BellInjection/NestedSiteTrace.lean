import NT.QuantumInformation.BellInjection.ReservoirCutLayout

open Finset Matrix
open scoped Classical BigOperators
namespace FastScramblers
noncomputable section

variable {I D : Type*} [Fintype I] [DecidableEq I]

/-- Gather two blocks of site coordinates in the order given by a site
equivalence. The alphabets have one factor per site. -/
def gatherSites {J K : Type*} (e : J⊕K ≃ I) (D : Type*) :
    (J→D)×(K→D) ≃ (I→D) :=
  (Equiv.sumArrowEquivProdArrow J K D).symm.trans (e.arrowCongr (Equiv.refl D))

@[simp] lemma gatherSites_left {J K : Type*} (e : J⊕K ≃ I) (a : J→D) (b : K→D) (x : J) :
    gatherSites e D (a,b) (e (Sum.inl x)) = a x := by
  change Sum.elim a b (e.symm (e (Sum.inl x))) = _
  rw [e.symm_apply_apply]
  rfl

@[simp] lemma gatherSites_right {J K : Type*} (e : J⊕K ≃ I) (a : J→D) (b : K→D) (x : K) :
    gatherSites e D (a,b) (e (Sum.inr x)) = b x := by
  change Sum.elim a b (e.symm (e (Sum.inr x))) = _
  rw [e.symm_apply_apply]
  rfl

abbrev CutSitesBasis (D : Type*) (S : Finset I) := ↥S → D

def siteCutEquiv (S : Finset I) (D : Type*) :
    CutSitesBasis D S × CutSitesBasis D Sᶜ ≃ (I→D) :=
  gatherSites (finset_partition_equiv S) D

lemma siteCutEquiv_at_left (S : Finset I) (a : CutSitesBasis D S) (b : CutSitesBasis D Sᶜ)
    (i : I) (hi : i∈S) : siteCutEquiv S D (a,b) i = a ⟨i,hi⟩ :=
  gatherSites_left (finset_partition_equiv S) a b ⟨i,hi⟩

lemma siteCutEquiv_at_right (S : Finset I) (a : CutSitesBasis D S) (b : CutSitesBasis D Sᶜ)
    (i : I) (hi : i∈Sᶜ) : siteCutEquiv S D (a,b) i=b ⟨i,hi⟩ :=
  gatherSites_right (finset_partition_equiv S) a b ⟨i,hi⟩

/-- If T is contained in S, separate the latter's site labels into
the retained T labels and the newly discarded labels. -/
def nestedInsideIndex {T S : Finset I} (h : T⊆S) : (↥T ⊕ ↥(S \ T : Finset I)) ≃ ↥S := by
  let e₁ : ↥T ≃ {x : ↥S // x.1∈T} :=
    { toFun := fun x => ⟨⟨x.1,h x.2⟩,x.2⟩
      invFun := fun x => ⟨x.1.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ↥(S \ T : Finset I) ≃ {x : ↥S // x.1∉T} :=
    { toFun := fun x => ⟨⟨x.1,(Finset.mem_sdiff.mp x.2).1⟩,(Finset.mem_sdiff.mp x.2).2⟩
      invFun := fun x => ⟨x.1.1,Finset.mem_sdiff.mpr ⟨x.1.2,x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e₁.sumCongr e₂).trans (Equiv.sumCompl (fun x : ↥S => x.1∈T))

/-- The complement of T is the disjoint union of the labels newly
discarded from S and the original complement of S. -/
def nestedOutsideIndex {T S : Finset I} (h : T⊆S) : (↥(S \ T : Finset I) ⊕ ↥(Sᶜ : Finset I)) ≃ ↥(Tᶜ : Finset I) := by
  let e₁ : ↥(S \ T : Finset I) ≃ {x : ↥(Tᶜ : Finset I) // x.1∈S} :=
    { toFun := fun x => ⟨⟨x.1,Finset.mem_compl.mpr (Finset.mem_sdiff.mp x.2).2⟩,
        (Finset.mem_sdiff.mp x.2).1⟩
      invFun := fun x => ⟨x.1.1,Finset.mem_sdiff.mpr ⟨x.2,Finset.mem_compl.mp x.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ↥(Sᶜ : Finset I) ≃ {x : ↥(Tᶜ : Finset I) // x.1∉S} :=
    { toFun := fun x => ⟨⟨x.1,Finset.mem_compl.mpr (fun ht => (Finset.mem_compl.mp x.2) (h ht))⟩,
        Finset.mem_compl.mp x.2⟩
      invFun := fun x => ⟨x.1.1,Finset.mem_compl.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e₁.sumCongr e₂).trans (Equiv.sumCompl (fun x : ↥(Tᶜ : Finset I) => x.1∈S))

def nestedInside {T S : Finset I} (h : T⊆S) (D : Type*) :
    CutSitesBasis D T × CutSitesBasis D (S \ T) ≃ CutSitesBasis D S :=
  gatherSites (nestedInsideIndex h) D

def nestedOutside {T S : Finset I} (h : T⊆S) (D : Type*) :
    CutSitesBasis D (S \ T) × CutSitesBasis D Sᶜ ≃ CutSitesBasis D Tᶜ :=
  gatherSites (nestedOutsideIndex h) D

theorem siteCutEquiv_nested {T S : Finset I} (h : T⊆S)
    (a : CutSitesBasis D T) (b : CutSitesBasis D (S \ T)) (c : CutSitesBasis D Sᶜ) :
    siteCutEquiv T D (a,nestedOutside h D (b,c)) =
      siteCutEquiv S D (nestedInside h D (a,b),c) := by
  funext i
  by_cases hs : i∈S
  · by_cases ht : i∈T
    · rw [siteCutEquiv_at_left T _ _ i ht,siteCutEquiv_at_left S _ _ i hs]
      exact (gatherSites_left (nestedInsideIndex h) a b ⟨i,ht⟩).symm
    · have hi : i∈S \ T := Finset.mem_sdiff.mpr ⟨hs,ht⟩
      rw [siteCutEquiv_at_right T _ _ i (Finset.mem_compl.mpr ht),siteCutEquiv_at_left S _ _ i hs]
      exact (gatherSites_left (nestedOutsideIndex h) b c ⟨i,hi⟩).trans
        (gatherSites_right (nestedInsideIndex h) a b ⟨i,hi⟩).symm
  · have htc : i∈Tᶜ := Finset.mem_compl.mpr (fun ht => hs (h ht))
    have hsc : i∈Sᶜ := Finset.mem_compl.mpr hs
    rw [siteCutEquiv_at_right T _ _ i htc,siteCutEquiv_at_right S _ _ i hsc]
    exact gatherSites_right (nestedOutsideIndex h) b c ⟨i,hsc⟩

variable [Fintype D]

def siteMarginal (S : Finset I) (M : Matrix (I→D) (I→D) ℂ) :
    Matrix (CutSitesBasis D S) (CutSitesBasis D S) ℂ :=
  traceOutRight (M.submatrix (siteCutEquiv S D) (siteCutEquiv S D))

/-- The actual smaller site marginal is the partial trace of the
larger site marginal in the nested coordinates. This is an identity
of finite matrix entries, not a bound on an abstract factorization. -/
theorem siteMarginal_nested {T S : Finset I} (h : T⊆S) (M : Matrix (I→D) (I→D) ℂ) :
    siteMarginal T M=traceOutRight ((siteMarginal S M).submatrix (nestedInside h D) (nestedInside h D)) := by
  ext a a'
  change (∑ e : CutSitesBasis D Tᶜ,M (siteCutEquiv T D (a,e)) (siteCutEquiv T D (a',e))) =
    ∑ b : CutSitesBasis D (S \ T),∑ c : CutSitesBasis D Sᶜ,
      M (siteCutEquiv S D (nestedInside h D (a,b),c))
        (siteCutEquiv S D (nestedInside h D (a',b),c))
  calc
    _ = ∑ q : CutSitesBasis D (S \ T) × CutSitesBasis D Sᶜ,
        M (siteCutEquiv T D (a,nestedOutside h D q))
          (siteCutEquiv T D (a',nestedOutside h D q)) :=
      ((nestedOutside h D).sum_comp
        (fun e => M (siteCutEquiv T D (a,e)) (siteCutEquiv T D (a',e)))).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [siteCutEquiv_nested h]

def referenceSiteCutEquiv (R : Type*) (S : Finset I) (D : Type*) :
    (R×CutSitesBasis D S)×CutSitesBasis D Sᶜ ≃ R×(I→D) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (siteCutEquiv S D))

def referenceSiteMarginal {R : Type*} (S : Finset I) (M : Matrix (R×(I→D)) (R×(I→D)) ℂ) :
    Matrix (R×CutSitesBasis D S) (R×CutSitesBasis D S) ℂ :=
  traceOutRight (M.submatrix (referenceSiteCutEquiv R S D) (referenceSiteCutEquiv R S D))

def nestedReferenceInside {T S : Finset I} (h : T⊆S) (R D : Type*) :
    (R×CutSitesBasis D T)×CutSitesBasis D (S \ T) ≃ R×CutSitesBasis D S :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (nestedInside h D))

theorem referenceSiteMarginal_nested {R : Type*} {T S : Finset I} (h : T⊆S)
    (M : Matrix (R×(I→D)) (R×(I→D)) ℂ) :
    referenceSiteMarginal T M=traceOutRight
      ((referenceSiteMarginal S M).submatrix (nestedReferenceInside h R D) (nestedReferenceInside h R D)) := by
  ext ⟨r,a⟩ ⟨s,a'⟩
  change (∑ e : CutSitesBasis D Tᶜ,M (r,siteCutEquiv T D (a,e)) (s,siteCutEquiv T D (a',e))) =
    ∑ b : CutSitesBasis D (S \ T),∑ c : CutSitesBasis D Sᶜ,
      M (r,siteCutEquiv S D (nestedInside h D (a,b),c))
        (s,siteCutEquiv S D (nestedInside h D (a',b),c))
  calc
    _ = ∑ q : CutSitesBasis D (S \ T) × CutSitesBasis D Sᶜ,
        M (r,siteCutEquiv T D (a,nestedOutside h D q))
          (s,siteCutEquiv T D (a',nestedOutside h D q)) :=
      ((nestedOutside h D).sum_comp
        (fun e => M (r,siteCutEquiv T D (a,e)) (s,siteCutEquiv T D (a',e)))).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [siteCutEquiv_nested h]

#print axioms siteCutEquiv_nested
#print axioms siteMarginal_nested
#print axioms referenceSiteMarginal_nested

end
end FastScramblers
