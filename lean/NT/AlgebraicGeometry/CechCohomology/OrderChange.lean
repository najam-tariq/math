import NT.AlgebraicGeometry.CechCohomology.IndexSubset

open Set
open scoped Classical

namespace SerreFAC.Cech
noncomputable section

/-- Standard order-independence of normalized alternating Čech
cohomology. Equivalently compare both orders through ordinary
ordered-tuple cohomology. -/
structure OrderComparison where
  exact_iff :
    ∀ {J X : Type} [TopologicalSpace X] (o p : LinearOrder J)
      (U : J → Set X) (A : Set X) (n : ℕ),
    @AllExact J X o _ U A n ↔ @AllExact J X p _ U A n

set_option backward.isDefEq.respectTransparency false in
theorem extend_order {J K : Type*} [oJ : LinearOrder J] (i : J → K) (hi : Function.Injective i) :
    ∃ p : LinearOrder K, letI := p; StrictMono i := by
  let S : Set K := range i
  letI oC : LinearOrder ↥Sᶜ := linearOrderOfSTO WellOrderingRel
  let e : J ⊕ ↥Sᶜ ≃ K := ((Equiv.ofInjective i hi).sumCongr (Equiv.refl ↥Sᶜ)).trans
    (Equiv.Set.sumCompl S)
  let tag (k : K) := toLex (e.symm k)
  have ti : Function.Injective tag := toLex.injective.comp e.symm.injective
  let r (a b : K) := tag a < tag b
  haveI : IsStrictTotalOrder K r := {
    irrefl := fun a => lt_irrefl (tag a)
    trans := fun a b c => @lt_trans _ _ (tag a) (tag b) (tag c)
    trichotomous := fun a b h₁ h₂ =>
      ti (((lt_trichotomy (tag a) (tag b)).resolve_left h₁).resolve_right h₂) }
  let p : LinearOrder K := linearOrderOfSTO r
  have htag (j : J) : e.symm (i j)=Sum.inl j := e.symm_apply_apply (Sum.inl j)
  refine ⟨p,fun j k hj => ?_⟩
  change r (i j) (i k)
  unfold r tag
  rw [htag,htag]
  exact (@Sum.Lex.inl_lt_inl_iff J ↥Sᶜ oJ.toLT oC.toLT j k).mpr hj

theorem indices_exact_any_order (O : OrderComparison) {J K X : Type} [o : LinearOrder K]
    [LinearOrder J] [TopologicalSpace X] (i : J → K) (hi : Function.Injective i)
    {U : K → Set X} {A : Set X} (hU : ∀ k∉range i, Disjoint (U k) A) (n : ℕ) :
    AllExact U A n ↔ AllExact (U ∘ i) A n := by
  obtain ⟨p,hp⟩ := extend_order i hi
  have hchange := O.exact_iff o p U A n
  letI := p
  let e : J ↪o K := OrderEmbedding.ofStrictMono i hp
  exact hchange.trans (indices_exact e hU n)

#print axioms extend_order
#print axioms indices_exact_any_order

end
end SerreFAC.Cech
