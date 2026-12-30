import NT.NetworkScience.DeletionOrdering.ConfigurationExplosion
import NT.NetworkScience.DeletionOrdering.ConfigurationQueue

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType

variable {A V : Type*} [Fintype A] [Fintype V]

def siteGraph (owner : A→V) (p : Pairing A) (live : V→Bool) : SimpleGraph V where
  Adj u v := (graph owner p).Adj u v ∧ live u ∧ live v
  symm := by intro _ _ h; exact ⟨(graph owner p).symm h.1,h.2.2,h.2.1⟩
  loopless.irrefl := fun _ h => h.1.1 rfl

instance (owner : A→V) (p : Pairing A) (live : V→Bool) :
    DecidableRel (siteGraph owner p live).Adj := fun _ _ => Classical.propDecidable _

variable (owner : A→V) (p : Pairing A) (live : V→Bool)

abbrev explodedGraph : SimpleGraph (V⊕A) := graph (explodeOwner owner live) p

lemma explodeOwner_left_iff (a : A) (v : V) :
    explodeOwner owner live a=Sum.inl v ↔ owner a=v ∧ live v := by
  unfold explodeOwner
  by_cases h : live (owner a)
  · constructor
    · intro he
      rw [if_pos h] at he
      exact ⟨Sum.inl.inj he,Sum.inl.inj he ▸ h⟩
    · rintro ⟨rfl,_⟩
      rw [if_pos h]
  · constructor
    · intro he
      rw [if_neg h] at he
      exact nomatch he
    · rintro ⟨rfl,hv⟩
      exact (h hv).elim

lemma explodeOwner_right_eq (a b : A) (h : explodeOwner owner live a=Sum.inr b) :
    a=b := by
  unfold explodeOwner at h
  by_cases he : live (owner a)
  · rw [if_pos he] at h
    exact nomatch h
  · rw [if_neg he] at h
    exact Sum.inr.inj h

theorem exploded_left_adj_iff (u v : V) :
    (explodedGraph owner p live).Adj (Sum.inl u) (Sum.inl v) ↔
      (siteGraph owner p live).Adj u v := by
  constructor
  · rintro ⟨hn,a,ha,hb⟩
    obtain ⟨ha,hu⟩ := (explodeOwner_left_iff owner live a u).mp ha
    obtain ⟨hb,hv⟩ := (explodeOwner_left_iff owner live (p.1 a) v).mp hb
    exact ⟨⟨fun h => hn (congrArg Sum.inl h),a,ha,hb⟩,hu,hv⟩
  · rintro ⟨⟨hn,a,ha,hb⟩,hu,hv⟩
    exact ⟨fun h => hn (Sum.inl.inj h),a,
      (explodeOwner_left_iff owner live a u).mpr ⟨ha,hu⟩,
      (explodeOwner_left_iff owner live (p.1 a) v).mpr ⟨hb,hv⟩⟩

lemma exploded_leaf_unique (a : A) {x y : V⊕A}
    (hx : (explodedGraph owner p live).Adj (Sum.inr a) x)
    (hy : (explodedGraph owner p live).Adj (Sum.inr a) y) : x=y := by
  obtain ⟨_,b,hb,he⟩ := hx
  obtain ⟨_,c,hc,hf⟩ := hy
  rw [explodeOwner_right_eq owner live b a hb] at he
  rw [explodeOwner_right_eq owner live c a hc] at hf
  exact he.symm.trans hf

/-- On walks between retained vertices, an excursion to a blown-up
leaf can only return along the same edge. Removing these excursions
gives a walk in the original retained graph. -/
theorem exploded_left_reachable (u v : V)
    (h : (explodedGraph owner p live).Reachable (Sum.inl u) (Sum.inl v)) :
    (siteGraph owner p live).Reachable u v := by
  obtain ⟨w⟩ := h
  have aux : ∀ k (u v : V) (w : (explodedGraph owner p live).Walk (Sum.inl u) (Sum.inl v)),
      w.length=k → (siteGraph owner p live).Reachable u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u v w hk
      cases w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ z _ e tail =>
        cases z with
        | inl z =>
          have hz : tail.length<k := by rw [← hk]; exact Nat.lt_succ_self _
          exact ((exploded_left_adj_iff owner p live u z).mp e).reachable.trans
            (ih tail.length hz z v tail rfl)
        | inr a =>
          cases tail with
          | @cons _ y _ h₂ rest =>
            have hy : y=Sum.inl u := exploded_leaf_unique owner p live a h₂ e.symm
            subst y
            have hlt : rest.length<k := by rw [← hk]; simp [SimpleGraph.Walk.length_cons]
            exact ih rest.length hlt u v rest rfl
  exact aux w.length u v w rfl

lemma reachable_closed {X : Type*} {G : SimpleGraph X} (T : Set X)
    (h : ∀ {a b}, a∈T → G.Adj a b → b∈T) {a b : X}
    (ha : a∈T) (hab : G.Reachable a b) : b∈T := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact ha
  | cons e _ ih => exact ih (h ha e)

lemma right_pair_closed (a b : A)
    (hab : (explodedGraph owner p live).Adj (Sum.inr a) (Sum.inr b)) :
    ∀ {x y : V⊕A}, x∈({Sum.inr a,Sum.inr b}:Set (V⊕A)) →
      (explodedGraph owner p live).Adj x y → y∈({Sum.inr a,Sum.inr b}:Set (V⊕A)) := by
  intro x y hx hh
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (exploded_leaf_unique owner p live a hh hab)
  · exact Or.inl (exploded_leaf_unique owner p live b hh hab.symm)

/-- In a component containing a retained left vertex, each blown-up
leaf is attached to a retained vertex of that same component. -/
theorem right_reachable_has_left_neighbor (a : A) (v : V)
    (h : (explodedGraph owner p live).Reachable (Sum.inr a) (Sum.inl v)) :
    ∃ u : V, (explodedGraph owner p live).Adj (Sum.inl u) (Sum.inr a) ∧
      (siteGraph owner p live).Reachable v u := by
  obtain ⟨w⟩ := h
  cases w with
  | @cons _ z _ e tail =>
    cases z with
    | inl z => exact ⟨z,e.symm,exploded_left_reachable owner p live v z ⟨tail.reverse⟩⟩
    | inr b =>
      have hmem := reachable_closed ({Sum.inr a,Sum.inr b}:Set (V⊕A))
        (right_pair_closed owner p live a b e) (by simp) (show _ from ⟨SimpleGraph.Walk.cons e tail⟩)
      simp at hmem

lemma graph_degree_le_config (own : A→V) (q : Pairing A) (v : V) :
    (graph own q).degree v ≤ degree own v := by
  have h : (graph own q).neighborFinset v ⊆ (ownerStubs own v).image (fun a => own (q.1 a)) := by
    intro w hw
    obtain ⟨_,a,ha,hb⟩ := ((graph own q).mem_neighborFinset v w).mp hw
    exact Finset.mem_image.mpr ⟨a,(in_ownerStubs _ _ _).mpr ha,hb⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- A component through a retained vertex is covered by the retained
component plus at most D leaves per retained vertex. -/
theorem exploded_component_bound (D : ℕ) (hD : ∀ v, degree owner v ≤ D) (v : V) :
    (FiniteGraph.component (explodedGraph owner p live) (Sum.inl v)).card ≤
      (D+1)*(FiniteGraph.component (siteGraph owner p live) v).card := by
  let T := FiniteGraph.component (siteGraph owner p live) v
  let cover (u : V) := insert (Sum.inl u) ((explodedGraph owner p live).neighborFinset (Sum.inl u))
  have hsub : FiniteGraph.component (explodedGraph owner p live) (Sum.inl v) ⊆ T.biUnion cover := by
    intro a ha
    have hr : (explodedGraph owner p live).Reachable (Sum.inl v) a := (Finset.mem_filter.mp ha).2
    cases a with
    | inl u =>
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,exploded_left_reachable owner p live v u hr⟩,Finset.mem_insert_self _ _⟩
    | inr a =>
      obtain ⟨u,hu,hr⟩ := right_reachable_has_left_neighbor owner p live a v hr.symm
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,
        Finset.mem_insert_of_mem (((explodedGraph owner p live).mem_neighborFinset _ _).mpr hu)⟩
  calc
    _ ≤ (T.biUnion cover).card := Finset.card_le_card hsub
    _ ≤ ∑ u∈T, (cover u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u∈T, (D+1) := by
      apply Finset.sum_le_sum
      intro u _
      apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      apply (graph_degree_le_config (explodeOwner owner live) p _).trans
      rw [explode_left_degree]
      split_ifs
      · exact hD _
      · exact Nat.zero_le _
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl),mul_comm]

lemma right_component_small_or_left (a : A) :
    (FiniteGraph.component (explodedGraph owner p live) (Sum.inr a)).card ≤ 2 ∨
      ∃ v : V, (explodedGraph owner p live).Reachable (Sum.inr a) (Sum.inl v) := by
  by_cases h : ∃ x, (explodedGraph owner p live).Adj (Sum.inr a) x
  · obtain ⟨x,hx⟩ := h
    cases x with
    | inl v => exact Or.inr ⟨v,hx.reachable⟩
    | inr b =>
      left
      have hs : FiniteGraph.component (explodedGraph owner p live) (Sum.inr a) ⊆
          ({Sum.inr a,Sum.inr b}:Finset (V⊕A)) := by
        intro x hx'
        have hr : (explodedGraph owner p live).Reachable (Sum.inr a) x :=
          (Finset.mem_filter.mp hx').2
        have hi := reachable_closed ({Sum.inr a,Sum.inr b}:Set (V⊕A))
          (right_pair_closed owner p live a b hx) (by simp) hr
        simpa using hi
      exact (Finset.card_le_card hs).trans Finset.card_le_two
  · left
    have hs : FiniteGraph.component (explodedGraph owner p live) (Sum.inr a) ⊆
        ({Sum.inr a}:Finset (V⊕A)) := by
      intro x hx'
      have hr : (explodedGraph owner p live).Reachable (Sum.inr a) x :=
        (Finset.mem_filter.mp hx').2
      obtain ⟨w⟩ := hr
      cases w with
      | nil => exact Finset.mem_singleton_self _
      | cons e _ => exact (h ⟨_,e⟩).elim
    exact (Finset.card_le_card hs).trans (by simp)

/-- A large component of the exploded matching cannot consist of
private leaves. A fraction at least 1/(D+1) of its vertices remain
connected after deleting these leaves. -/
theorem exploded_large_component_transfer (D k : ℕ) (hD : ∀ v, degree owner v ≤ D)
    (hk : 2<k) (h : ∃ x, k ≤ (FiniteGraph.component (explodedGraph owner p live) x).card) :
    ∃ v : V, k ≤ (D+1)*(FiniteGraph.component (siteGraph owner p live) v).card := by
  obtain ⟨x,hx⟩ := h
  cases x with
  | inl v => exact ⟨v,hx.trans (exploded_component_bound owner p live D hD v)⟩
  | inr a =>
    rcases right_component_small_or_left owner p live a with hsmall | ⟨v,hreach⟩
    · exact (Nat.not_lt_of_ge (hx.trans hsmall) hk).elim
    · rw [FiniteGraph.component_eq _ hreach] at hx
      exact ⟨v,hx.trans (exploded_component_bound owner p live D hD v)⟩

#print axioms exploded_large_component_transfer

#print axioms exploded_left_reachable
#print axioms exploded_component_bound

end OneType
end
end Newman
