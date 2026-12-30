import NT.MetricGeometry.SparseBranches.ArclengthFold
import Mathlib.Topology.Compactness.Compact

open Set
open scoped NNReal
namespace SparseBranching
noncomputable section

theorem pointAt_pointRaw {n : ℕ} (p : Point n) :
    pointAt (pointRaw p).1 (pointRaw p).2=p := by
  apply pointRaw_injective n
  exact Prod.ext rfl (pointRaw_normalized p)

instance realPositionCompact : CompactSpace RealPosition :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The actual arclength realization is a finite union of isometric
copies of the compact unit interval. -/
instance arclength_compact (n : ℕ) : CompactSpace (Point n) := by
  apply isCompact_univ_iff.mp
  have h : (univ : Set (Point n))=⋃ s : Sheet n,Set.range (fun x : RealPosition => pointAt x s) := by
    ext p
    simp only [mem_univ,Set.mem_iUnion,Set.mem_range,true_iff]
    exact ⟨(pointRaw p).2,(pointRaw p).1,pointAt_pointRaw p⟩
  rw [h]
  exact isCompact_iUnion fun s => isCompact_range (pointAt_isometry s).continuous

def baseCoordinate {n : ℕ} (p : Point n) : RealPosition := (pointRaw p).1

theorem baseCoordinate_dist_le {n : ℕ} (p q : Point n) :
    dist (baseCoordinate p) (baseCoordinate q)≤dist p q := by
  change |(pointRaw p).1.val-(pointRaw q).1.val|≤routeDistance (pointRaw p) (pointRaw q)
  exact routeDistance_coordinate _ _

theorem baseCoordinate_lipschitz (n : ℕ) : LipschitzWith 1 (@baseCoordinate n) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [NNReal.coe_one,one_mul] using baseCoordinate_dist_le p q

theorem arclengthFold_lipschitz (n : ℕ) : LipschitzWith 1 (arclengthFold n) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [NNReal.coe_one,one_mul] using arclengthFold_dist_le n p q

theorem arclengthFold_base (n : ℕ) (p : Point (n+1)) :
    baseCoordinate (arclengthFold n p)=baseCoordinate p := rfl

lemma realNormalize_dyadic {n : ℕ} (t : Position n) (s : Sheet n) :
    realNormalize (dyadicPoint t) s=normalizeSheet t s := by
  funext j
  by_cases h : midpointAt t j
  · have h' := (dyadicPoint_mem_wormhole t j).mpr h
    simp [realNormalize,normalizeSheet,h,h']
  · have h' : dyadicPoint t∉wormholeSet n j := mt (dyadicPoint_mem_wormhole t j).mp h
    simp [realNormalize,normalizeSheet,h,h']

/-- The vertices of the exact finite graph embed in this metric
realization at their dyadic points and canonical sheet labels. -/
def realizeVertex {n : ℕ} (v : Vertex n) : Point n :=
  pointAt (dyadicPoint v.val.1) v.val.2

theorem realizeVertex_injective (n : ℕ) :
    Function.Injective (@realizeVertex n) := by
  intro v w h
  have h₁ := congrArg (fun p : Point n => (pointRaw p).1) h
  have h₂ := congrArg (fun p : Point n => (pointRaw p).2) h
  change dyadicPoint v.val.1=dyadicPoint w.val.1 at h₁
  change realNormalize (dyadicPoint v.val.1) v.val.2=realNormalize (dyadicPoint w.val.1) w.val.2 at h₂
  rw [realNormalize_dyadic,realNormalize_dyadic,v.property,w.property] at h₂
  exact Subtype.ext (Prod.ext (dyadicPoint_injective n h₁) h₂)

theorem realizeVertex_representative {n : ℕ} (t : Position n) (s : Sheet n) :
    realizeVertex (makeVertex t s)=pointAt (dyadicPoint t) s := by
  apply pointRaw_injective n
  apply Prod.ext
  · rfl
  · change realNormalize (dyadicPoint t) (normalizeSheet t s)=realNormalize (dyadicPoint t) s
    rw [realNormalize_dyadic,realNormalize_dyadic,normalizeSheet_idempotent]

/-- An actual graph edge has the claimed dyadic length, and both
endpoints lie on the very same isometric sheet. -/
theorem edge_length (n : ℕ) (e : Edges n) :
    dist (realizeVertex (leftEndpoint e)) (realizeVertex (rightEndpoint e))=radius n := by
  unfold leftEndpoint rightEndpoint
  rw [realizeVertex_representative,realizeVertex_representative,(pointAt_isometry e.2).dist_eq]
  change |(e.1.val:ℝ)/(2:ℝ)^n-((e.1.val+1:ℕ):ℝ)/(2:ℝ)^n|=radius n
  have hn : 0<(2:ℝ)^n := by positivity
  rw [← sub_div,abs_div,abs_of_pos hn]
  push_cast
  have he : (e.1.val:ℝ)-((e.1.val:ℝ)+1)= -1 := by ring
  rw [he,abs_neg,abs_one]
  unfold radius
  simp only [one_div,inv_pow]

#print axioms arclength_compact
#print axioms realizeVertex_injective
#print axioms edge_length

end
end SparseBranching
