import NT.MetricGeometry.SparseBranches.MeasuredIncidence
import NT.MetricGeometry.SparseBranches.OpenFolds
import NT.MetricGeometry.SparseBranches.FiniteGraphs
import Mathlib.Analysis.Convex.PathConnected

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

lemma baseInterval_pathConnected : PathConnectedSpace RealPosition :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)

lemma pointAt_switch_eq {n : ℕ} (x : RealPosition) (s t : Sheet n)
    (h : ∀ j, x∉wormholeSet n j → s j=t j) : pointAt x s=pointAt x t := by
  apply pointRaw_injective n
  apply Prod.ext
  · rfl
  · change realNormalize x s=realNormalize x t
    funext j
    by_cases hj : x∈wormholeSet n j
    · simp [realNormalize,hj]
    · simpa [realNormalize,hj] using h j hj

theorem Route.joined {n : ℕ} {p q : RawPoint n} {a : ℝ} (h : Route n p q a) :
    Joined (pointAt p.1 p.2) (pointAt q.1 q.2) := by
  induction h with
  | along x y s =>
    letI := baseInterval_pathConnected
    exact ⟨(PathConnectedSpace.somePath x y).map (pointAt_isometry s).continuous⟩
  | switch x s t h =>
    change Joined (pointAt x s) (pointAt x t)
    rw [pointAt_switch_eq x s t h]
  | join h g ih ig => exact ih.trans ig

instance level_pathConnected (n : ℕ) : PathConnectedSpace (Point n) :=
  ⟨⟨pointAt ⟨0,by norm_num⟩ (fun _ => false)⟩, by
    intro p q
    obtain ⟨a,h⟩ := all_routable (pointRaw p) (pointRaw q)
    simpa only [pointAt_pointRaw] using h.joined⟩

theorem arclengthFold_edgeArc_image (n : ℕ) (e : Edges (n+1)) :
    arclengthFold n '' edgeArc (n+1) e = closedHalfEdge n (subdividedFoldEdge n e) := by
  unfold edgeArc closedHalfEdge
  rw [image_image,refinedEdgePosition_fold]
  congr 1
  funext x
  exact arclengthFold_pointAt n x e.2

theorem arclengthFold_isometryOn_edgeArc (n : ℕ) (e : Edges (n+1)) :
    Isometry (fun p : edgeArc (n+1) e => arclengthFold n p.val) := by
  apply Isometry.of_dist_eq
  rintro ⟨p,⟨x,hx,rfl⟩⟩ ⟨q,⟨y,hy,rfl⟩⟩
  change dist (arclengthFold n (pointAt x e.2)) (arclengthFold n (pointAt y e.2))=
    dist (pointAt x e.2) (pointAt y e.2)
  rw [arclengthFold_pointAt,arclengthFold_pointAt,(pointAt_isometry _).dist_eq,
    (pointAt_isometry _).dist_eq]

theorem arclengthFold_fiber_uniform (n : ℕ) {p q : Point (n+1)}
    (h : arclengthFold n p=arclengthFold n q) : dist p q≤2*radius (n+1) := by
  apply (arclengthFold_fiber_le n h).trans
  classical
  unfold fiberBudget
  split
  · rfl
  · exact mul_nonneg (by norm_num) (radius_pos _).le

/-- At a square step a degree-four vertex is within one edge
length of every point, including a point in the interior of an edge. -/
theorem degreeFour_within_edgeLength (n : ℕ) (h : IsBranchStep n) (p : Point (n+1)) :
    ∃ v : Vertex (n+1), (levelGraph (n+1)).degree v=4 ∧
      dist p (realizeVertex v)≤radius (n+1) := by
  let x := (pointRaw p).1
  let s := (pointRaw p).2
  obtain ⟨y,hy,hd⟩ := nearby_newest_wormhole n h x
  obtain ⟨t,ht,rfl⟩ := hy
  have ht' := (newestBit_midpoint_iff_odd n h t).mp ht
  refine ⟨makeVertex t s,?_,?_⟩
  · obtain ⟨k,hk,he⟩ := h
    have hh : ∀ (j : ℕ) (t : Position j) (s : Sheet j), k^2=j → t.val%2=1 →
        (levelGraph j).degree (makeVertex t s)=4 := by
      intro j tj sj hj hjodd
      subst j
      exact graph_new_midpoint_degree_four k hk tj sj hjodd
    exact hh (n+1) t s he ht'
  · rw [realizeVertex_representative,← pointAt_pointRaw p]
    change dist (pointAt x s) (pointAt (dyadicPoint t) s)≤radius (n+1)
    rw [(pointAt_isometry s).dist_eq]
    exact hd

theorem limit_near_degreeFour (n : ℕ) (h : IsBranchStep n) (p : TowerLimit) :
    ∃ v : Vertex (n+1), (levelGraph (n+1)).degree v=4 ∧
      dist p (levelSection (n+1) (realizeVertex v))≤radius (n+1)+distortionBudget (n+1) := by
  obtain ⟨v,hv,hd⟩ := degreeFour_within_edgeLength n h (project (n+1) p)
  refine ⟨v,hv,?_⟩
  have hb := project_dist_error (n+1) p (levelSection (n+1) (realizeVertex v))
  rw [project_levelSection] at hb
  exact hb.trans (add_le_add_left hd _)

/-- The normalized projected distance to vertices of degree at
least three is bounded by one at arbitrarily large levels. -/
theorem arbitrarily_fine_branching (p : TowerLimit) (N : ℕ) :
    ∃ n>N, ∃ v : Vertex n, 3≤(levelGraph n).degree v ∧
      dist (project n p) (realizeVertex v)/radius n≤1 := by
  let n := (N+1)^2-1
  have hn : (N+1)^2=n+1 := by
    unfold n
    have h : 0<(N+1)^2 := by positivity
    omega
  have hstep : IsBranchStep n := ⟨N+1,by omega,hn⟩
  obtain ⟨v,hv,hd⟩ := degreeFour_within_edgeLength n hstep (project (n+1) p)
  refine ⟨n+1,?_,v,by rw [hv]; decide,(div_le_iff₀ (radius_pos (n+1))).mpr ?_⟩
  · rw [← hn]
    nlinarith
  · simpa only [one_mul] using hd

#print axioms level_pathConnected
#print axioms arclengthFold_isometryOn_edgeArc
#print axioms degreeFour_within_edgeLength
#print axioms arbitrarily_fine_branching

end
end SparseBranching
