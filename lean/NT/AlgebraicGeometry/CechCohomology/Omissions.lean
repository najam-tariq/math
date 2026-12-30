import NT.AlgebraicGeometry.CechCohomology.PairSpace

open Set

namespace SerreFAC
noncomputable section
open scoped Classical

variable {I : Type*} [LinearOrder I]

abbrev Omissions (I : Type*) [LinearOrder I] := I → Finset (Edge I)

def Retained (F : Omissions I) (e : Edge I) : Prop := e∉F e.lo ∧ e∉F e.hi

theorem retained_anti {F G : Omissions I} (h : ∀ a, F a ⊆ G a) {e : Edge I} :
    Retained G e → Retained F e :=
  fun h' => ⟨fun t => h'.1 (h _ t),fun t => h'.2 (h _ t)⟩

theorem retained_iff_endpoints {F : Omissions I} {a b : I} {e : Edge I}
    (h : a≠b) (ha : e.Incident a) (hb : e.Incident b) :
    Retained F e ↔ e∉F a ∧ e∉F b := by
  obtain ⟨l,r,hlr⟩ := e
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (h (ha.trans hb.symm)).elim
  · subst a; subst b; rfl
  · subst a; subst b; exact and_comm
  · exact (h (ha.trans hb.symm)).elim

theorem exists_retained [Uncountable I] (F : Omissions I) :
    ∃ e : Edge I, Retained F e := by
  let f := Infinite.natEmbedding I
  let bad (n : ℕ) : Set I := ↑((F (f n)).image Edge.lo ∪ (F (f n)).image Edge.hi)
  let U : Set I := range f ∪ ⋃ n, bad n
  have hUn : U.Countable := (countable_range f).union
    (countable_iUnion fun n => (Finset.finite_toSet _).countable)
  have h : U ≠ univ := fun he => not_countable_univ (he ▸ hUn)
  obtain ⟨b,_,hb⟩ := not_subset.mp fun hle => h (eq_univ_iff_forall.mpr fun _ => hle trivial)
  have hneq (n : ℕ) : f n≠b :=
    fun he => hb (Or.inl ⟨n,he⟩)
  let e (n : ℕ) := Edge.pair (f n) b (hneq n)
  have eInc (n : ℕ) : (e n).Incident (f n) ∧ (e n).Incident b :=
    Edge.pair_incident _ _ _
  have inj : Function.Injective e := by
    intro n m hnm
    have i₁ := (eInc n).1
    have i₂ := (eInc m).1
    have ib := (eInc n).2
    rw [← hnm] at i₂
    apply f.injective
    rcases ib with ib | ib <;> rcases i₁ with i₁ | i₁ <;> rcases i₂ with i₂ | i₂
    all_goals first | exact i₁.trans i₂.symm |
      exact (hneq n (i₁.trans ib.symm)).elim |
      exact (hneq m (i₂.trans ib.symm)).elim
  have hSome : ∃ n, e n∉F b := by
    by_contra! hAll
    have hf : Function.Injective (fun n => (⟨e n,hAll n⟩ : ↑(F b))) :=
      fun n m he => inj (congrArg Subtype.val he)
    haveI : Infinite (↑(F b)) := Infinite.of_injective _ hf
    exact not_finite (↑(F b))
  obtain ⟨n,hn⟩ := hSome
  refine ⟨e n,(retained_iff_endpoints (hneq n) (eInc n).1 (eInc n).2).mpr ⟨?_,hn⟩⟩
  intro hne
  apply hb
  right
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  rcases (eInc n).2 with h₀ | h₁
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e n,hne,h₀.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e n,hne,h₁.symm⟩)

/-- A family dies exactly when finitely many omissions per vertex
cover its support. There is no global finite bound on their sizes. -/
def killable (I : Type*) [LinearOrder I] : AddSubgroup (Edge I → ℤ) where
  carrier := {x | ∃ F : Omissions I, ∀ e, Retained F e → x e=0}
  zero_mem' := ⟨fun _ => ∅,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨fun a => F a∪G a,fun e he => ?_⟩
    simp [hF _ (retained_anti (fun _ => Finset.subset_union_left) he),
      hG _ (retained_anti (fun _ => Finset.subset_union_right) he)]
  neg_mem' := by
    rintro x ⟨F,hF⟩
    exact ⟨F,fun e he => by simp [hF _ he]⟩

abbrev EdgeQuotient (I : Type*) [LinearOrder I] := (Edge I → ℤ) ⧸ killable I

def ones (I : Type*) [LinearOrder I] : Edge I → ℤ := fun _ => 1

theorem ones_not_killable [Uncountable I] : ones I ∉ killable I := by
  rintro ⟨F,hF⟩
  obtain ⟨e,he⟩ := exists_retained F
  exact one_ne_zero (hF e he)

theorem ones_nonzero [Uncountable I] :
    QuotientAddGroup.mk' (killable I) (ones I) ≠ 0 := by
  intro h
  apply ones_not_killable (I := I)
  exact (QuotientAddGroup.eq_zero_iff (ones I)).mp h

theorem real_pair_quotient_nonzero :
    ∃ x : EdgeQuotient ℝ, x≠0 :=
  ⟨QuotientAddGroup.mk' (killable ℝ) (ones ℝ),ones_nonzero⟩

#print axioms exists_retained
#print axioms real_pair_quotient_nonzero

end
end SerreFAC
