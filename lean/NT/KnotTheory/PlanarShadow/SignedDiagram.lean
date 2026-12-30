import NT.KnotTheory.PlanarShadow.CyclicMoves
import NT.KnotTheory.PlanarShadow.Statement

namespace Kauffman.Virtual

/-- In Turaev's convention the arrow orders the positive tangent
basis. Writhe is stored separately, so a negative arrow points from the
underpass to the overpass. See Virtual strings, §§9.1–9.2. -/
abbrev SignedArrow := Flat.Arrow × Bool
abbrev Code := List SignedArrow

def forget (d : Code) : Flat.String := d.map Prod.fst

def relabel (f : ℕ → ℕ) (e : SignedArrow) : SignedArrow := (Flat.mapArrow f e.1,e.2)

@[simp] theorem forget_nil : forget []=[] := rfl

@[simp] theorem forget_cons (e : SignedArrow) (d : Code) : forget (e::d)=e.1::forget d := rfl

@[simp] theorem forget_append (d t : Code) : forget (d++t)=forget d++forget t :=
  List.map_append

@[simp] theorem forget_relabel (d : Code) (f : ℕ → ℕ) :
    forget (d.map (relabel f))=(forget d).map (Flat.mapArrow f) := by
  simp [forget,List.map_map,Function.comp_def,relabel]

/-- Generators (a)_ad, (b)_ad, and (c)_ad of Turaev §9.1, along
with orientation preserving homeomorphisms of the core circle. The
arcs in these moves are cyclic and need not avoid the numbering cut.
An arrow diagram has distinct endpoints, enforced in Diagram below. -/
inductive Move : Code → Code → Prop
  | reorder {s t} (h : s.Perm t) : Move s t
  | changeCut {s} (f : ℕ → ℕ)
      (hinj : Set.InjOn f {x | x ∈ Flat.ends (forget s)})
      (h : Flat.PreservesTurn f (forget s)) : Move s (s.map (relabel f))
  | curl {s a b} (sign : Bool) (h : Flat.CyclicGap a b (forget s)) :
      Move s (((a,b),sign)::s)
  | bigon {s a A b B} (sign : Bool)
      (ha : Flat.ShortArc a A ((b,B)::forget s))
      (hb : Flat.ShortArc b B ((a,A)::forget s)) :
      Move s ([((a,b),sign),((B,A),!sign)]++s)
  | triangle {s a A b B c C}
      (ha : Flat.CyclicGap a A ([(b,B),(c,C)]++forget s))
      (hb : Flat.CyclicGap b B ([(c,C),(a,A)]++forget s))
      (hc : Flat.CyclicGap c C ([(a,A),(b,B)]++forget s)) :
      Move ([((A,b),true),((B,c),true),((C,a),false)]++s)
        ([((a,B),true),((b,C),true),((c,A),false)]++s)

theorem Move.forget_homotopic {s t : Code} (h : Move s t) :
    Flat.Homotopic (forget s) (forget t) := by
  cases h with
  | reorder h =>
    exact Relation.EqvGen.rel _ _ (Flat.Move.reorder (h.map Prod.fst))
  | changeCut f hi h =>
    rw [forget_relabel]
    exact Relation.EqvGen.rel _ _ (Flat.Move.relabel f hi h)
  | curl sign h =>
    exact Flat.cyclicCurl h
  | bigon sign ha hb =>
    exact Flat.cyclicBigon ha hb
  | triangle ha hb hc =>
    exact Flat.cyclicTriangle ha hb hc

def Diagram := {d : Code // (Flat.ends (forget d)).Nodup}

/-- The oriented virtual knot relation, using the signed arrow diagram
generating system of Turaev §9.1. -/
def Isotopic : Diagram → Diagram → Prop :=
  Relation.EqvGen (fun s t : Diagram => Move s.val t.val)

def unknot : Diagram := ⟨[],by decide⟩

theorem Isotopic.forget_homotopic {s t : Diagram} (h : Isotopic s t) :
    Flat.Homotopic (forget s.val) (forget t.val) := by
  induction h with
  | rel _ _ h => exact h.forget_homotopic
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

def writhe (vs : List Visit) (j : ℕ) : Bool :=
  ((vs.find? fun v => v.label==j).map Visit.positive).getD false

def signedCode (vs : List Visit) (labels : List ℕ) : Code :=
  (flatArrowCode vs labels).zip (labels.map (writhe vs))

@[simp] theorem forget_signedCode (vs : List Visit) (labels : List ℕ) :
    forget (signedCode vs labels)=flatArrowCode vs labels := by
  unfold forget signedCode
  rw [List.map_fst_zip]
  simp [flatArrowCode]

/-- The actual signed Gauss diagram read from the archived braid. -/
def witnessDiagram : Diagram := ⟨signedCode diagramVisits (List.range 8),by decide⟩

theorem witness_not_isotopic_unknot :
    ¬ Isotopic witnessDiagram unknot := by
  intro h
  have hf := h.forget_homotopic
  change Flat.Homotopic (forget (signedCode diagramVisits (List.range 8))) [] at hf
  rw [forget_signedCode] at hf
  exact Flat.witness_nontrivial_flat hf

#print axioms Isotopic.forget_homotopic
#print axioms witness_not_isotopic_unknot

end Kauffman.Virtual
