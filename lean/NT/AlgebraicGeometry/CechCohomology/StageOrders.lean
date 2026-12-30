import NT.AlgebraicGeometry.CechCohomology.MonoRefinement

open Set Topology
open scoped Classical

namespace SerreFAC
noncomputable section
open Block Cech

variable {I : Type} [LinearOrder I]

/-- A separate type of ordinary labels, with no ambient ordering
inherited from inclusion between open sets. -/
structure OrdBox (R : ConcreteStage I) where
  edge : Edge I
  box : ↥(R.boxes edge)

abbrev FiberBox (R : ConcreteStage I) (e : Edge I) := {j : OrdBox R // j.edge=e}
abbrev OrderedLabel (R : ConcreteStage I) := OrdBox R ⊕ₗ I

def orderedTag (R : ConcreteStage I) (j : OrderedLabel R) : R.Label :=
  match ofLex j with
  | Sum.inl b => Sum.inr ⟨b.edge,b.box⟩
  | Sum.inr a => Sum.inl a

def tagOrdered (R : ConcreteStage I) (j : R.Label) : OrderedLabel R :=
  match j with
  | Sum.inl a => toLex (Sum.inr a)
  | Sum.inr ⟨e,b⟩ => toLex (Sum.inl ⟨e,b⟩)

@[simp] theorem orderedTag_inverse (R : ConcreteStage I) (j : R.Label) :
    orderedTag R (tagOrdered R j)=j := by rcases j with a | ⟨e,b⟩ <;> rfl

def orderedOpen (R : ConcreteStage I) : OrderedLabel R → Set (Space I) :=
  R.openSet ∘ orderedTag R

theorem orderedCover (R : ConcreteStage I) : IsCover (orderedOpen R) :=
  ⟨fun j => R.isCover.open_member _,fun x => by
    obtain ⟨j,hj⟩ := R.isCover.covers x
    exact ⟨tagOrdered R j,by simpa [orderedOpen] using hj⟩⟩

theorem ordered_refines {R : ConcreteStage I} {J : Type*} {W : J → Set (Space I)}
    (h : Refines R.openSet W) : Refines (orderedOpen R) W := fun j => h (orderedTag R j)

def fiberCover (R : ConcreteStage I) (e : Edge I) : FiberBox R e → Set Cylinder :=
  fun j => j.val.box.val

theorem fiber_good (R : ConcreteStage I) (e : Edge I) : ∀ j, Box (fiberCover R e j) :=
  fun j => R.sub j.val.edge j.val.box.property

theorem fiber_covers (R : ConcreteStage I) (e : Edge I) : ∀ x, ∃ j, x∈fiberCover R e j := by
  intro x
  obtain ⟨b,hb,hx⟩ := R.covers e x
  exact ⟨⟨⟨e,⟨b,hb⟩⟩,rfl⟩,hx⟩

def orderedLocalTag (R : ConcreteStage I) (e : Edge I) :
    WithTop (WithTop (FiberBox R e)) → OrderedLabel R
  | .none => toLex (Sum.inr e.hi)
  | .some .none => toLex (Sum.inr e.lo)
  | .some (.some j) => toLex (Sum.inl j.val)

def orderedLocalEmbedding (R : ConcreteStage I) [LinearOrder (OrdBox R)] (e : Edge I) :
    WithTop (WithTop (FiberBox R e)) ↪o OrderedLabel R := by
  apply OrderEmbedding.ofStrictMono (orderedLocalTag R e)
  rintro (_|(_|a)) (_|(_|b)) h
  · exact (lt_irrefl _ h).elim
  · exact (WithTop.not_top_lt _ h).elim
  · exact (WithTop.not_top_lt _ h).elim
  · exact Sum.Lex.inr_lt_inr_iff.mpr e.ordered
  · exact (lt_irrefl _ h).elim
  · exact (WithTop.not_top_lt _ (WithTop.coe_lt_coe.mp h)).elim
  · exact Sum.Lex.inl_lt_inr _ _
  · exact Sum.Lex.inl_lt_inr _ _
  · have h' : (a : WithTop (FiberBox R e)) < (b : WithTop (FiberBox R e)) :=
      (@WithTop.coe_lt_coe (WithTop (FiberBox R e)) _ _ _).mp h
    have h'' : a<b := (@WithTop.coe_lt_coe (FiberBox R e) _ _ _).mp h'
    exact Sum.Lex.inl_lt_inl_iff.mpr h''

structure StageParent (S R : ConcreteStage I) where
  omissions : omitLe R.omitted S.omitted
  box : ∀ e, ↥(S.boxes e) → ↥(R.boxes e)
  box_sub : ∀ e j, j.val ⊆ (box e j).val

def StageParent.ofFiner {S R : ConcreteStage I} (h : S.Finer R) : StageParent S R where
  omissions := h.1
  box := fun e j => ⟨Classical.choose (h.2 e j.val j.property),
    (Classical.choose_spec (h.2 e j.val j.property)).1⟩
  box_sub := fun e j => (Classical.choose_spec (h.2 e j.val j.property)).2

def StageParent.ordinary {S R : ConcreteStage I} (p : StageParent S R) :
    OrdBox S → OrdBox R := fun b => ⟨b.edge,p.box b.edge b.box⟩

def StageParent.label {S R : ConcreteStage I} (p : StageParent S R) (j : OrderedLabel S) :
    OrderedLabel R :=
  match ofLex j with
  | Sum.inl b => toLex (Sum.inl (p.ordinary b))
  | Sum.inr a => toLex (Sum.inr a)

def StageParent.parent {S R : ConcreteStage I} (p : StageParent S R) :
    Parent (orderedOpen S) (orderedOpen R) where
  label := p.label
  subset := by
    rintro (⟨e,j⟩|a)
    · exact Set.image_mono (p.box_sub e j)
    · exact PairSpace.atOpen_anti a (p.omissions a)

structure TieBox (R : ConcreteStage I) where
  val : OrdBox R

noncomputable instance (R : ConcreteStage I) : LinearOrder (TieBox R) :=
  linearOrderOfSTO WellOrderingRel

@[reducible] def targetBoxOrder {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] : LinearOrder (OrdBox S) :=
  LinearOrder.lift' (fun j => toLex (p.ordinary j, (⟨j⟩ : TieBox S)))
    (fun _ _ h => congrArg (fun k => (ofLex k).2.val) h)

theorem StageParent.ordinary_monotone {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] :
    letI := targetBoxOrder p
    Monotone p.ordinary := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  intro a b h
  have hh : toLex (p.ordinary a, (⟨a⟩ : TieBox S)) ≤ toLex (p.ordinary b, (⟨b⟩ : TieBox S)) := h
  exact Prod.Lex.monotone_fst _ _ hh

def StageParent.mono {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] :
    letI : LinearOrder (OrdBox S) := targetBoxOrder p
    MonoParent (orderedOpen S) (orderedOpen R) := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  refine ⟨p.parent,?_⟩
  rintro (a|a) (b|b) h
  · exact Sum.Lex.inl_le_inl_iff.mpr (p.ordinary_monotone (Sum.Lex.inl_le_inl_iff.mp h))
  · exact Sum.Lex.inl_le_inr _ _
  · exact (Sum.Lex.not_inr_le_inl h).elim
  · exact Sum.Lex.inr_le_inr_iff.mpr (Sum.Lex.inr_le_inr_iff.mp h)

def StageParent.localMono {S R : ConcreteStage I} (p : StageParent S R) [LinearOrder (OrdBox R)]
    (e : Edge I) :
    letI : LinearOrder (OrdBox S) := targetBoxOrder p
    MonoParent (fiberCover S e) (fiberCover R e) := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  exact ⟨⟨fun j => ⟨p.ordinary j.val,j.property⟩,fun j => p.box_sub j.val.edge j.val.box⟩,
    fun _ _ h => p.ordinary_monotone h⟩

theorem StageParent.local_square {S R : ConcreteStage I} (p : StageParent S R)
    [LinearOrder (OrdBox R)] (e : Edge I) :
    letI : LinearOrder (OrdBox S) := targetBoxOrder p
    ∀ j : WithTop (WithTop (FiberBox S e)),
    p.label (orderedLocalTag S e j) =
      orderedLocalTag R e ((((p.localMono e).liftTop Block.B).liftTop Block.C).val.label j) := by
  letI : LinearOrder (OrdBox S) := targetBoxOrder p
  intro j
  rcases j with _ | (_ | j) <;> rfl

#print axioms StageParent.mono
#print axioms orderedLocalEmbedding
#print axioms StageParent.local_square

end
end SerreFAC
