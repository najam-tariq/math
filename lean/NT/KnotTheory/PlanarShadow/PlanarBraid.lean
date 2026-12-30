import NT.KnotTheory.PlanarShadow.Diagram
import NT.KnotTheory.PlanarShadow.RealShadow

namespace Kauffman.Plane

abbrev MarkedVertex := Grid × Option ℕ

def rowVertex (p row : ℕ) : MarkedVertex := ((2*(p:ℤ),2*(row:ℤ)),none)

/-- In the row band, follow the strand from its current position,
inserting the midpoint precisely at a real crossing. Coordinates have
been doubled to make all vertices integral. -/
def drawRows : List Level → ℕ → ℕ → ℕ × List MarkedVertex
  | [], p, row => (p,[rowVertex p row])
  | l::ls, p, row =>
    let q := swapAdjacent l.left p
    let (f,rest) := drawRows ls q (row+1)
    let cross := (encounter p l).toList.map fun v =>
      (((2*(l.left:ℤ)+1,2*(row:ℤ)+1):Grid),some v.label)
    (f,rowVertex p row::(cross++rest))

/-- A nested exterior closure from the bottom point of a slot to its
top point. The bottom and top endpoints are supplied by the next
and previous row traversals. -/
def exterior (rows p : ℕ) : List MarkedVertex :=
  let x := 2*(p:ℤ)
  let t := 2*((p:ℤ)+1)
  let y := 2*(rows:ℤ)+t
  [((x,y),none),((-t,y),none),((-t,-t),none),((x,-t),none)]

def closedPath (w : List Level) : ℕ → ℕ → List MarkedVertex
  | 0,_ => []
  | k+1,p =>
    let (q,vs) := drawRows w p 0
    vs ++ exterior w.length q ++ closedPath w k q

def shadowPath : List MarkedVertex := closedPath classical 3 0

theorem shadowPath_length : shadowPath.length=55 := by decide

def shadowVertex (i : Fin 55) : MarkedVertex :=
  shadowPath.get ⟨i.val,by simpa only [shadowPath_length] using i.isLt⟩

def shadowPolygon : Polygon 55 :=
  ⟨fun i => (shadowVertex i).1,fun i => (shadowVertex i).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_edge_tests :
    ∀ i j : Fin 55, i<j → MeetsExactly (shadowPolygon.edge i) (shadowPolygon.edge j) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_no_degenerate_edges :
    ∀ i, shadowPolygon.site i≠shadowPolygon.site (Polygon.next i) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_vertices_match : ∀ i j, i≠j →
    (shadowPolygon.site i=shadowPolygon.site j ↔ shadowPolygon.SameTag i j) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_tags_twice : ∀ i, shadowPolygon.tag i≠none →
    ∃ j, i≠j ∧ shadowPolygon.tag i=shadowPolygon.tag j := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_vertex_multiplicity :
    ∀ i, (Finset.univ.filter (fun j => shadowPolygon.site j=shadowPolygon.site i)).card≤2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_straight_test : ∀ i, shadowPolygon.tag i≠none →
    detZ (shadowPolygon.incoming i) (shadowPolygon.outgoing i)=0 ∧
    dotZ (shadowPolygon.incoming i) (shadowPolygon.outgoing i)<0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shadow_transverse_test : ∀ i j, i≠j → shadowPolygon.SameTag i j →
    detZ (shadowPolygon.incoming i) (shadowPolygon.incoming j)≠0 := by
  decide +kernel

theorem shadowPolygon_generic : shadowPolygon.Generic where
  edge_ne := shadow_no_degenerate_edges
  edge_intersections := by
    intro i j hne x hi hj
    obtain h|h := lt_or_gt_of_ne hne
    · exact common_point_is_endpoint (shadow_edge_tests i j h) hi hj
    · exact (common_point_is_endpoint (shadow_edge_tests j i h) hj hi).symm
  vertex_match := shadow_vertices_match
  tagged_twice := shadow_tags_twice
  vertex_at_most_two := shadow_vertex_multiplicity
  straight_crossing := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := shadow_straight_test i hi
    rw [det_embed,dot_embed]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  transverse := by
    intro i j hi htag
    rw [det_embed]
    exact_mod_cast shadow_transverse_test i j hi htag

set_option maxRecDepth 8192 in
theorem shadowPolygon_code : shadowPolygon.code=diagramVisits.map Visit.label := by
  decide +kernel

/-- The code of the counterexample is realized by an immersed real
polygonal circle with exactly the indicated transverse double points. -/
theorem witness_unsigned_shadow_planar : IsPlanarUnsignedCode (diagramVisits.map Visit.label) :=
  ⟨55,by decide,shadowPolygon.toRealPolygon,
    shadowPolygon.realPolygon_generic (by decide) shadowPolygon_generic,shadowPolygon_code⟩

#print axioms shadow_edge_tests
#print axioms witness_unsigned_shadow_planar

end Kauffman.Plane
