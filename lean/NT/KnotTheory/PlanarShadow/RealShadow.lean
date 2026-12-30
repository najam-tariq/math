import NT.KnotTheory.PlanarShadow.ClosedPolygon

namespace Kauffman.Plane

open Set

/-- Real data of an immersed polygonal parameter circle. No grid or
braid is assumed in the definition of a planar shadow. -/
structure RealPolygon (n : ℕ) where
  vertex : Fin n → Point
  tag : Fin n → Option ℕ

namespace RealPolygon

variable {n : ℕ} (P : RealPolygon n)

def arcPoint (i : Fin n) (t : ℝ) : Point :=
  P.vertex i+t • (P.vertex (Polygon.next i)-P.vertex i)

def point : CurveParam n → Point
  | .inl i => P.vertex i
  | .inr (i,t) => P.arcPoint i t.val

def incoming (i : Fin n) : Point := P.vertex (Polygon.prev i)-P.vertex i
def outgoing (i : Fin n) : Point := P.vertex (Polygon.next i)-P.vertex i

def code : List ℕ := (List.ofFn P.tag).filterMap id

structure Generic : Prop where
  connected_loop : ∃ f : ℝ → Point, ContinuousOn f (Icc (0:ℝ) n) ∧ f 0=f n ∧
    ∀ i : Fin n, ∀ x∈Polygon.interval i, f x=P.arcPoint i (x-i.val)
  no_constant_edge : ∀ i, P.vertex i≠P.vertex (Polygon.next i)
  exact_collisions : ∀ s t : CurveParam n, P.point s=P.point t ↔
    s=t ∨ ∃ i j, s=.inl i ∧ t=.inl j ∧ i≠j ∧ P.tag i≠none ∧ P.tag i=P.tag j
  each_crossing : ∀ i, P.tag i≠none → ∃ j, i≠j ∧ P.tag i=P.tag j
  no_triple : ∀ i j k, i≠j → P.vertex j=P.vertex i → P.vertex k=P.vertex i → k=i ∨ k=j
  straight : ∀ i, P.tag i≠none → det (P.incoming i) (P.outgoing i)=0 ∧
    dot (P.incoming i) (P.outgoing i)<0
  transverse : ∀ i j, i≠j → P.tag i≠none → P.tag i=P.tag j →
    det (P.incoming i) (P.incoming j)≠0

end RealPolygon

def IsPlanarUnsignedCode (w : List ℕ) : Prop :=
  ∃ (n : ℕ) (_ : 0<n) (P : RealPolygon n), P.Generic ∧ P.code=w

namespace Polygon

variable {n : ℕ} (P : Polygon n)

def toRealPolygon : RealPolygon n := ⟨fun i => embed (P.site i),P.tag⟩

@[simp] theorem realPolygon_point (t : CurveParam n) :
    P.toRealPolygon.point t=P.draw t := by cases t <;> rfl

theorem realPolygon_generic (hn : 0<n) (hP : P.Generic) : P.toRealPolygon.Generic where
  connected_loop := P.closed_realization hn
  no_constant_edge := fun i he => hP.edge_ne i (embed_injective he)
  exact_collisions := by
    intro s t
    simpa only [realPolygon_point, toRealPolygon,SameTag] using P.draw_eq_iff hP s t
  each_crossing := hP.tagged_twice
  no_triple := by
    intro i j k hij hj hk
    by_contra! hne
    let A := Finset.univ.filter (fun j => P.site j=P.site i)
    have hsubset : ({i,j,k} : Finset (Fin n))⊆A := by
      have hji := embed_injective hj
      have hki := embed_injective hk
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [A,hji,hki]
    have hle : ({i,j,k} : Finset (Fin n)).card≤2 :=
      (Finset.card_le_card hsubset).trans (hP.vertex_at_most_two i)
    simp [hij,hne.1.symm,hne.2.symm] at hle
  straight := by
    intro i hi
    simpa [RealPolygon.incoming,RealPolygon.outgoing,toRealPolygon,incoming,outgoing] using
      hP.straight_crossing i hi
  transverse := by
    intro i j hne h₁ h₂
    simpa [RealPolygon.incoming,toRealPolygon,incoming] using hP.transverse i j hne ⟨h₁,h₂⟩

end Polygon
end Kauffman.Plane
