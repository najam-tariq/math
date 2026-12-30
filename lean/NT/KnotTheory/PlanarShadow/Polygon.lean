import NT.KnotTheory.PlanarShadow.PlaneSegments

namespace Kauffman.Plane

open Set
open scoped Convex

/-- A cyclic polygon specified by the successive grid vertices. The tags
name crossings, and do not pick an overpass. -/
structure Polygon (n : ℕ) where
  site : Fin n → Grid
  tag : Fin n → Option ℕ

abbrev OpenEdgeParam (n : ℕ) := Fin n × {t : ℝ // t∈Ioo (0:ℝ) 1}
/-- Distinct points of the parameter circle: the n vertices and the
open unit interval of each of the n edges. -/
abbrev CurveParam (n : ℕ) := Fin n ⊕ OpenEdgeParam n

namespace Polygon

variable {n : ℕ} (P : Polygon n)

def next (i : Fin n) : Fin n := finRotate n i
def prev (i : Fin n) : Fin n := (finRotate n).symm i

def edge (i : Fin n) : GridEdge := (P.site i,P.site (next i))
def incoming (i : Fin n) : Grid := P.site (prev i)-P.site i
def outgoing (i : Fin n) : Grid := P.site (next i)-P.site i

def drawOnEdge (i : Fin n) (t : ℝ) : Point :=
  embed (P.site i)+t • (embed (P.site (next i))-embed (P.site i))

def draw : CurveParam n → Point
  | .inl i => embed (P.site i)
  | .inr (i,t) => P.drawOnEdge i t.val

def code : List ℕ := (List.ofFn P.tag).filterMap id

def SameTag (i j : Fin n) : Prop := P.tag i≠none ∧ P.tag i=P.tag j
  deriving Decidable

/-- A generic polygonal immersion: distinct edges can meet only where
both end, and every repeated vertex has exactly two branches, each
straight through the crossing, with transverse directions. -/
structure Generic : Prop where
  edge_ne : ∀ i, P.site i≠P.site (next i)
  edge_intersections : ∀ i j, i≠j → ∀ x∈trace (P.edge i), x∈trace (P.edge j) →
    Endpoint (P.edge i) x ∧ Endpoint (P.edge j) x
  vertex_match : ∀ i j, i≠j → (P.site i=P.site j ↔ P.SameTag i j)
  tagged_twice : ∀ i, P.tag i≠none → ∃ j, i≠j ∧ P.tag i=P.tag j
  vertex_at_most_two : ∀ i, (Finset.univ.filter (fun j => P.site j=P.site i)).card≤2
  straight_crossing : ∀ i, P.tag i≠none →
    det (embed (P.incoming i)) (embed (P.outgoing i))=0 ∧
    dot (embed (P.incoming i)) (embed (P.outgoing i))<0
  transverse : ∀ i j, i≠j → P.SameTag i j →
    det (embed (P.incoming i)) (embed (P.incoming j))≠0

theorem drawOnEdge_mem (i : Fin n) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    P.drawOnEdge i t∈trace (P.edge i) := by
  change _∈[embed (P.site i) -[ℝ] embed (P.site (next i))]
  rw [segment_eq_image']
  exact ⟨t,ht,rfl⟩

theorem drawOnEdge_inj {i : Fin n} (hi : P.site i≠P.site (next i)) :
    Function.Injective (P.drawOnEdge i) := by
  have hv : embed (P.site (next i))-embed (P.site i)≠0 :=
    sub_ne_zero.mpr (fun he => hi (embed_injective he).symm)
  intro s t he
  exact smul_left_injective ℝ hv (add_left_cancel he)

@[simp] theorem drawOnEdge_zero (i : Fin n) : P.drawOnEdge i 0=embed (P.site i) := by
  simp [drawOnEdge]

@[simp] theorem drawOnEdge_one (i : Fin n) :
    P.drawOnEdge i 1=embed (P.site (next i)) := by
  simp [drawOnEdge]

theorem drawOnEdge_interior {i : Fin n} (hi : P.site i≠P.site (next i)) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) 1) : ¬Endpoint (P.edge i) (P.drawOnEdge i t) := by
  intro h
  rcases h with h|h
  · have he := P.drawOnEdge_inj hi (h.trans (P.drawOnEdge_zero i).symm)
    exact ht.1.ne' he
  · have he := P.drawOnEdge_inj hi (h.trans (P.drawOnEdge_one i).symm)
    exact ht.2.ne he

theorem interior_disjoint_vertex (hP : P.Generic) (i j : Fin n)
    (t : {t : ℝ // t∈Ioo (0:ℝ) 1}) : P.draw (.inr (i,t))≠P.draw (.inl j) := by
  intro h
  change P.drawOnEdge i t.val=embed (P.site j) at h
  have hn := P.drawOnEdge_interior (hP.edge_ne i) t.property
  by_cases hij : i=j
  · subst j
    exact hn (Or.inl h)
  · have hi := P.drawOnEdge_mem i (Ioo_subset_Icc_self t.property)
    have hj : P.drawOnEdge i t.val∈trace (P.edge j) := by
      rw [h,← P.drawOnEdge_zero j]
      exact P.drawOnEdge_mem j (by simp)
    exact hn (hP.edge_intersections i j hij _ hi hj).1

/-- The actual parametrized real polygon has precisely the advertised
double points. This conclusion excludes interior intersections, a
vertex landing in an edge, and accidental extra repeated vertices. -/
theorem draw_eq_iff (hP : P.Generic) (s t : CurveParam n) :
    P.draw s=P.draw t ↔ s=t ∨ ∃ i j, s=.inl i ∧ t=.inl j ∧ i≠j ∧ P.SameTag i j := by
  constructor
  · intro h
    rcases s with i|⟨i,a⟩ <;> rcases t with j|⟨j,b⟩
    · by_cases he : i=j
      · exact Or.inl (congrArg Sum.inl he)
      · exact Or.inr ⟨i,j,rfl,rfl,he,(hP.vertex_match i j he).mp (embed_injective h)⟩
    · exact (P.interior_disjoint_vertex hP j i b h.symm).elim
    · exact (P.interior_disjoint_vertex hP i j a h).elim
    · by_cases he : i=j
      · subst j
        have hr := P.drawOnEdge_inj (hP.edge_ne i) h
        exact Or.inl (by rw [show a=b from Subtype.ext hr])
      · have hi := P.drawOnEdge_mem i (Ioo_subset_Icc_self a.property)
        have hj : P.drawOnEdge i a.val∈trace (P.edge j) := by
          rw [show P.drawOnEdge i a.val=P.drawOnEdge j b.val from h]
          exact P.drawOnEdge_mem j (Ioo_subset_Icc_self b.property)
        exact (P.drawOnEdge_interior (hP.edge_ne i) a.property
          (hP.edge_intersections i j he _ hi hj).1).elim
  · rintro (rfl|⟨i,j,rfl,rfl,hne,ht⟩)
    · rfl
    · exact congrArg embed ((hP.vertex_match i j hne).mpr ht)

end Polygon
end Kauffman.Plane
