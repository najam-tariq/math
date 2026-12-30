import NT.AlgebraicGeometry.CechCohomology.CechComplex

open Set

namespace SerreFAC.Cech
noncomputable section
open scoped Classical

variable {J X E : Type*} [LinearOrder J] [TopologicalSpace X]
variable {U : J → Set X}

def restrictCycles {A B : Set X} (h : A⊆B) (n : ℕ) : cycles U B n →+ cycles U A n where
  toFun := fun c => ⟨restrict h c.val,by
    change δ (restrict h c.val)=0
    rw [← restrict_δ,(show δ c.val=0 from c.property)]
    rfl⟩
  map_zero' := rfl
  map_add' := by intro c d; rfl

theorem covers_boundaries {A B : Set X} (h : A⊆B) (n : ℕ) :
    boundaries U B n ≤
      ((QuotientAddGroup.mk' (boundaries U A n)).comp (restrictCycles (U := U) h (n+1))).ker := by
  intro c hc
  obtain ⟨u,hu⟩ := hc
  apply (QuotientAddGroup.eq_zero_iff ((restrictCycles (U := U) h (n+1)) c)).mpr
  refine ⟨restrict h u,?_⟩
  change δ (restrict h u)=restrict h c.val
  rw [← restrict_δ,show δ u=c.val from hu]

def Hrestrict {A B : Set X} (h : A⊆B) (n : ℕ) : Hpos U B n →+ Hpos U A n :=
  QuotientAddGroup.lift (boundaries U B n)
    ((QuotientAddGroup.mk' (boundaries U A n)).comp (restrictCycles h (n+1)))
    (covers_boundaries h n)

theorem Hrestrict_rep {A B : Set X} (h : A⊆B) (n : ℕ) (c : cycles U B (n+1)) :
    Hrestrict h n (QuotientAddGroup.mk' (boundaries U B n) c) =
      QuotientAddGroup.mk' (boundaries U A n) (restrictCycles h (n+1) c) := rfl

def intoProduct {P : E → Set X} (A : Set X) (n : ℕ) :
    Hpos U A n →+ (∀ e, Hpos U (A∩P e) n) where
  toFun := fun z e => Hrestrict (inter_subset_left : A∩P e ⊆ A) n z
  map_zero' := by funext e; exact map_zero _
  map_add' := by intro z w; funext e; exact map_add _ _ _

theorem product_cohomology {P : E → Set X} (H : Pieces P) {A : Set X} (n : ℕ)
    (cov : ∀ k≥n, ∀ t : Tuple J k, ∀ x∈domain U t∩A, ∃ e, x∈P e) :
    Function.Bijective (intoProduct (U := U) (P := P) A n) := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff]
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U A n) z
    have h (e : E) : ∃ v : cochains U (A∩P e) n, δ v=restrict inter_subset_left c.val := by
      have he := congrFun (show intoProduct A n (QuotientAddGroup.mk' (boundaries U A n) c)=0
        from hz) e
      change Hrestrict (inter_subset_left : A∩P e ⊆ A) n
        (QuotientAddGroup.mk' (boundaries U A n) c)=0 at he
      rw [Hrestrict_rep] at he
      exact (QuotientAddGroup.eq_zero_iff _).mp he
    choose v hv using h
    obtain ⟨w,hw⟩ := split_cochains H (cov n le_rfl) v
    apply (QuotientAddGroup.eq_zero_iff c).mpr
    refine ⟨w,restrict_jointly_inj (cov (n+1) (by omega)) fun e => ?_⟩
    change restrict (inter_subset_left : A∩P e ⊆ A) (δ w) = restrict inter_subset_left c.val
    rw [restrict_δ,hw e,hv e]
  · intro z
    have h (e : E) : ∃ c : cycles U (A∩P e) (n+1),
        QuotientAddGroup.mk' (boundaries U (A∩P e) n) c=z e :=
      QuotientAddGroup.mk'_surjective (boundaries U (A∩P e) n) (z e)
    choose c hc using h
    obtain ⟨u,hu⟩ := split_cochains H (cov (n+1) (by omega)) fun e => (c e).val
    have hU : δ u=0 := by
      apply restrict_jointly_inj (cov (n+2) (by omega))
      intro e
      rw [restrict_δ,hu e,(show δ (c e).val=0 from (c e).property)]
      rfl
    refine ⟨QuotientAddGroup.mk' (boundaries U A n) ⟨u,hU⟩,?_⟩
    funext e
    change Hrestrict (inter_subset_left : A∩P e ⊆ A) n
      (QuotientAddGroup.mk' (boundaries U A n) ⟨u,hU⟩)=z e
    rw [Hrestrict_rep,← hc e]
    congr 1
    exact Subtype.ext (hu e)

#print axioms product_cohomology

end
end SerreFAC.Cech
