import NT.AlgebraicGeometry.CechCohomology.CechComplex

open Set
open scoped Classical

namespace SerreFAC.Cech
noncomputable section

variable {J K X : Type*} [LinearOrder J] [LinearOrder K] [TopologicalSpace X]

def mapTuple (e : J ↪o K) {n : ℕ} (t : Tuple J n) : Tuple K n :=
  ⟨e ∘ t.val,e.strictMono.comp t.property⟩

omit [TopologicalSpace X] in
theorem mapTuple_injective (e : J ↪o K) (n : ℕ) : Function.Injective (mapTuple e (n := n)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact e.injective (congrArg (fun t : Tuple K n => t.val i) h)

omit [TopologicalSpace X] in
theorem unmapTuple (e : J ↪o K) {n : ℕ} (t : Tuple K n)
    (h : ∀ i, t.val i∈range e) : ∃ s, mapTuple e s=t := by
  choose a ha using h
  have hmono : StrictMono a := by
    intro i j hij
    exact e.lt_iff_lt.mp (by rw [ha i,ha j]; exact t.property hij)
  exact ⟨⟨a,hmono⟩,Subtype.ext (funext ha)⟩

def forgetIndices (e : J ↪o K) {U : K → Set X} {A : Set X} {n : ℕ} :
    cochains U A n →+ cochains (U ∘ e) A n where
  toFun := fun c t => c (mapTuple e t)
  map_zero' := rfl
  map_add' := by intros; rfl

theorem forgetIndices_d (e : J ↪o K) {U : K → Set X} {A : Set X} {n : ℕ}
    (c : cochains U A n) : forgetIndices e (δ c)=δ (forgetIndices e c) := by
  apply cochain_ext
  intro t x
  change δ c (mapTuple e t) x = δ (forgetIndices e c) t x
  simp only [δ_value]
  rfl

theorem forgetIndices_surj (e : J ↪o K) (U : K → Set X) (A : Set X) (n : ℕ) :
    Function.Surjective (forgetIndices e (U := U) (A := A) (n := n)) := by
  intro c
  let d : cochains U A n := fun t =>
    if h : ∃ s : Tuple J n, mapTuple e s=t then
      pull (show domain U t∩A ⊆ domain (U ∘ e) (Classical.choose h)∩A by
        intro x hx
        have hEq := congrArg (domain U) (Classical.choose_spec h)
        exact ⟨hEq.symm ▸ hx.1,hx.2⟩) (c (Classical.choose h))
    else 0
  refine ⟨d,cochain_ext fun t x => ?_⟩
  have h : ∃ s : Tuple J n, mapTuple e s=mapTuple e t := ⟨t,rfl⟩
  change d (mapTuple e t) x=c t x
  simp only [d,dif_pos h,pull_apply]
  exact eval_tuple_eq c (mapTuple_injective e n (Classical.choose_spec h)) rfl

def NullOffRange (e : J ↪o K) (U : K → Set X) (A : Set X) : Prop :=
  ∀ k∉range e, Disjoint (U k) A

theorem forgetIndices_inj (e : J ↪o K) {U : K → Set X} {A : Set X} (hU : NullOffRange e U A)
    (n : ℕ) : Function.Injective (forgetIndices e (U := U) (A := A) (n := n)) := by
  intro c d h
  apply cochain_ext
  intro t x
  by_cases ht : ∀ i, t.val i∈range e
  · obtain ⟨s,hs⟩ := unmapTuple e t ht
    subst t
    exact DFunLike.congr_fun (congrFun h s) x
  · push Not at ht
    obtain ⟨i,hi⟩ := ht
    exact (Set.disjoint_left.mp (hU (t.val i) hi) (x.property.1 i) x.property.2).elim

theorem indices_exact (e : J ↪o K) {U : K → Set X} {A : Set X} (hU : NullOffRange e U A)
    (n : ℕ) : AllExact U A n ↔ AllExact (U ∘ e) A n := by
  constructor
  · intro h c hc
    obtain ⟨c',hc'⟩ := forgetIndices_surj e U A (n+1) c
    have hz : δ c'=0 := by
      apply forgetIndices_inj e hU
      rw [forgetIndices_d,hc',hc,map_zero]
    obtain ⟨u,hu⟩ := h _ hz
    exact ⟨forgetIndices e u,by rw [← forgetIndices_d,hu,hc']⟩
  · intro h c hc
    have hz : δ (forgetIndices e c)=0 := by rw [← forgetIndices_d,hc,map_zero]
    obtain ⟨u,hu⟩ := h _ hz
    obtain ⟨v,hv⟩ := forgetIndices_surj e U A n u
    exact ⟨v,forgetIndices_inj e hU _ (by rw [forgetIndices_d,hv,hu])⟩

#print axioms indices_exact

end
end SerreFAC.Cech
