import NT.NetworkScience.DeletionOrdering.ConfigurationQueue

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace OneType

open Match

variable {A V : Type*} [Fintype A] [Fintype V]
  (owner : A→V)

abbrev OwnerFiber (v : V) := {a : A // owner a=v}

abbrev GraphLabeling (G : SimpleGraph V) := ∀ v, OwnerFiber owner v ≃ G.neighborSet v

/-- A genuinely simple configuration has neither loops nor repeated
edges. Reading a simple graph by forgetting duplicates alone does not
impose this condition. -/
structure IsSimpleMatching (p : Bare A) : Prop where
  loopless : ∀ a, owner (p.1 a) ≠ owner a
  noParallel : ∀ a b, owner a=owner b → owner (p.1 a)=owner (p.1 b) → a=b

abbrev SimpleRep (G : SimpleGraph V) :=
  {p : Bare A // IsSimpleMatching owner p ∧ graph owner (bareEquiv p)=G}

namespace GraphLabeling

variable {owner} {G : SimpleGraph V} (L : GraphLabeling owner G)

def stubAt {u v : V} (h : G.Adj u v) : OwnerFiber owner u :=
  (L u).symm ⟨v,h⟩

def target (a : A) : G.neighborSet (owner a) := L (owner a) ⟨a,rfl⟩

def mate (a : A) : A := (L.stubAt (L.target a).2.symm).1

lemma mate_owner (a : A) : owner (L.mate a)=(L.target a).1 :=
  (L.stubAt (L.target a).2.symm).2

lemma mate_for_fiber {u : V} (a : OwnerFiber owner u) :
    L.mate a.1=(L.stubAt (L u a).2.symm).1 := by
  rcases a with ⟨a,ha⟩
  subst u
  rfl

lemma mate_at {u v : V} (h : G.Adj u v) : L.mate (L.stubAt h).1=(L.stubAt h.symm).1 := by
  have he := L.mate_for_fiber (L.stubAt h)
  exact he.trans (congrArg (fun z : G.neighborSet u => (L.stubAt z.2.symm).1)
    ((L u).apply_symm_apply ⟨v,h⟩))

lemma mate_involutive : Function.Involutive L.mate := by
  intro a
  have h : (L.stubAt (L.target a).2).1=a := by
    unfold stubAt target
    rw [show (⟨((L (owner a)) ⟨a,rfl⟩).1,((L (owner a)) ⟨a,rfl⟩).2⟩ : G.neighborSet (owner a))=
      (L (owner a)) ⟨a,rfl⟩ from rfl,Equiv.symm_apply_apply]
  rw [show L.mate a=(L.stubAt (L.target a).2.symm).1 from rfl,L.mate_at]
  exact h

lemma no_loop (a : A) : owner (L.mate a) ≠ owner a := by
  rw [L.mate_owner]
  exact (L.target a).2.ne.symm

lemma target_for_fiber {u : V} (a : OwnerFiber owner u) :
    (L.target a.1).1=(L u a).1 := by
  rcases a with ⟨a,ha⟩
  subst u
  rfl

lemma no_parallel (a b : A) (h : owner a=owner b) (hd : owner (L.mate a)=owner (L.mate b)) : a=b := by
  rw [L.mate_owner,L.mate_owner] at hd
  have hp (v : V) (x y : OwnerFiber owner v) (hh : (L v x).1=(L v y).1) : x.1=y.1 :=
    congrArg Subtype.val ((L v).injective (Subtype.ext hh))
  exact hp (owner a) ⟨a,rfl⟩ ⟨b,h.symm⟩
    ((L.target_for_fiber (⟨a,rfl⟩ : OwnerFiber owner (owner a))).symm.trans
      (hd.trans (L.target_for_fiber (⟨b,h.symm⟩ : OwnerFiber owner (owner a)))))

def toBare : Bare A :=
  ⟨⟨L.mate,L.mate,L.mate_involutive,L.mate_involutive⟩,
    L.mate_involutive,fun a h => L.no_loop a (congrArg owner h)⟩

theorem graph_eq : graph owner (bareEquiv L.toBare)=G := by
  ext u v
  constructor
  · rintro ⟨_,a,ha,hb⟩
    change owner (L.mate a)=v at hb
    have he : (L.target a).1=v := (L.mate_owner a).symm.trans hb
    rw [← he,← ha]
    exact (L.target a).2
  · intro h
    refine ⟨h.ne,(L.stubAt h).1,(L.stubAt h).2,?_⟩
    change owner (L.mate (L.stubAt h).1)=v
    rw [L.mate_at]
    exact (L.stubAt h.symm).2

def toRep : SimpleRep owner G :=
  ⟨L.toBare,⟨L.no_loop,L.no_parallel⟩,L.graph_eq⟩

end GraphLabeling

namespace SimpleRep

variable {owner} {G : SimpleGraph V} (p : SimpleRep owner G)

def labelVertex (v : V) : OwnerFiber owner v ≃ G.neighborSet v := by
  let f (a : OwnerFiber owner v) : G.neighborSet v := ⟨owner (p.1.1 a.1),by
    have he : (graph owner (bareEquiv p.1)).Adj v (owner (p.1.1 a.1)) :=
      ⟨fun h => p.2.1.loopless a.1 (h.symm.trans a.2.symm),a.1,a.2,rfl⟩
    change G.Adj v (owner (p.1.1 a.1))
    exact (congrArg (fun H : SimpleGraph V => H.Adj v (owner (p.1.1 a.1))) p.2.2) ▸ he⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    exact p.2.1.noParallel _ _ (a.2.trans b.2.symm) (congrArg Subtype.val h)
  · intro w
    have hw : (graph owner (bareEquiv p.1)).Adj v w.1 :=
      (congrArg (fun H : SimpleGraph V => H.Adj v w.1) p.2.2).symm ▸ w.2
    obtain ⟨_,a,ha,hb⟩ := hw
    exact ⟨⟨a,ha⟩,Subtype.ext hb⟩

def labels : GraphLabeling owner G := p.labelVertex

lemma labelVertex_target (v : V) (a : OwnerFiber owner v) :
    (p.labelVertex v a).1=owner (p.1.1 a.1) := rfl

lemma recovered_mate (a : A) : p.labels.mate a=p.1.1 a := by
  let N := p.labels.target a
  let b : OwnerFiber owner N.1 := ⟨p.1.1 a,rfl⟩
  have hImg : p.labels N.1 b=⟨owner a,N.2.symm⟩ := by
    apply Subtype.ext
    change owner (p.1.1 (p.1.1 a))=owner a
    rw [p.1.2.involutive]
  change ((p.labels N.1).symm ⟨owner a,N.2.symm⟩).1=p.1.1 a
  rw [← hImg,Equiv.symm_apply_apply]

def equivLabeling : SimpleRep owner G ≃ GraphLabeling owner G where
  toFun p := p.labels
  invFun L := L.toRep
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    exact p.recovered_mate
  right_inv L := by
    funext v
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change owner (L.mate a.1)=(L v a).1
    rw [L.mate_owner]
    rcases a with ⟨a,h⟩
    subst v
    rfl

end SimpleRep

/-- Every simple graph with the prescribed degrees has the same
number of labeled-stub representations, the product of degree
factorials. -/
theorem simple_rep_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v,Fintype.card (OwnerFiber owner v)=G.degree v) :
    Fintype.card (SimpleRep owner G) = ∏ v,(G.degree v)! := by
  rw [Fintype.card_congr (SimpleRep.equivLabeling (G := G) (owner := owner))]
  unfold GraphLabeling
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro v _
  have he : Fintype.card (OwnerFiber owner v)=Fintype.card (G.neighborSet v) := by
    rw [hdeg,SimpleGraph.card_neighborSet_eq_degree]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he),hdeg]

#print axioms simple_rep_count

end OneType
end
end Newman
