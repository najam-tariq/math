import NT.NetworkScience.IsolatedCenter.MeshData
import Mathlib.Analysis.Complex.Norm

namespace Flock

abbrev Shape := Pt → ℂ

def qint (a b : ℤ) : ℤ := a*a+a*b+b*b

def qdiff (i j : Pt) : ℤ :=
  qint ((lattice i).1-(lattice j).1) ((lattice i).2-(lattice j).2)

def SameEdge (e : Pt × Pt) (i j : Pt) : Prop :=
  (e.1=i ∧ e.2=j) ∨ (e.1=j ∧ e.2=i)

instance (e : Pt × Pt) (i j : Pt) : Decidable (SameEdge e i j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

theorem edge_unit_lattice (e : Edge) : qdiff (edges e).1 (edges e).2=1 := by
  revert e
  decide +kernel

theorem edge_growth (e : Edge) (he : e≠0) :
    edgeParent e < e ∧ SameEdge (edges (edgeParent e)) (pivot e) (leg₁ e) ∧
    SameEdge (edges e) (pivot e) (leg₂ e) ∧ qdiff (leg₁ e) (leg₂ e)=1 := by
  revert e
  decide +kernel

theorem walk_growth (i : Pt) (hi : i≠0) :
    walkParent i < i ∧
      SameEdge (edges (walkEdge i)) (walk (walkParent i)) (walk i) := by
  revert i
  decide +kernel

theorem walk_onto (i : Pt) : walk (walkIndex i)=i := by
  revert i
  decide +kernel

theorem lattice_radius (i : Pt) : 3 ≤ qint (lattice i).1 (lattice i).2 ∧
    qint (lattice i).1 (lattice i).2 ≤ 9 := by
  revert i
  decide +kernel

theorem lattice_separation (i j : Pt) (h : i≠j) :
    qdiff i j=1 ∨ 3 ≤ qdiff i j := by
  revert i j
  decide +kernel

theorem lattice_center_re : (∑ i : Pt, (lattice i).1)=0 := by decide +kernel
theorem lattice_center_im : (∑ i : Pt, (lattice i).2)=0 := by decide +kernel

noncomputable section

def embed (a b : ℝ) : ℂ := ⟨a+b/2,b * Real.sqrt 3 / 2⟩

def ref : Shape := fun i => embed (lattice i).1 (lattice i).2

theorem embed_normSq (a b : ℝ) : ‖embed a b‖^2 = a*a+a*b+b*b := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change (a+b/2)*(a+b/2) + (b*Real.sqrt 3/2)*(b*Real.sqrt 3/2) = _
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  ring_nf
  linear_combination (b^2/4) * hs

theorem embed_sub (a b c d : ℝ) : embed a b - embed c d = embed (a-c) (b-d) := by
  apply Complex.ext <;> simp [embed,Complex.sub_re,Complex.sub_im] <;> ring

theorem ref_norm_sq (i : Pt) : ‖ref i‖^2 = (qint (lattice i).1 (lattice i).2 : ℝ) := by
  unfold ref
  rw [embed_normSq]
  push_cast [qint]
  rfl

theorem ref_gap_sq (i j : Pt) : ‖ref i-ref j‖^2 = (qdiff i j : ℝ) := by
  unfold ref
  rw [embed_sub,embed_normSq]
  push_cast [qint,qdiff]
  rfl

theorem ref_unit {i j : Pt} (h : qdiff i j=1) : ‖ref j-ref i‖=1 := by
  have hs := ref_gap_sq i j
  rw [h,Int.cast_one,norm_sub_rev] at hs
  nlinarith [norm_nonneg (ref j-ref i)]

theorem same_edge_unit {e : Edge} {i j : Pt} (h : SameEdge (edges e) i j) : ‖ref j-ref i‖=1 := by
  have hu := ref_unit (edge_unit_lattice e)
  rcases h with ⟨hi,hj⟩|⟨hi,hj⟩
  · rwa [hi,hj] at hu
  · rwa [hi,hj,norm_sub_rev] at hu

theorem ref_radius (i : Pt) : Real.sqrt 3 ≤ ‖ref i‖ ∧ ‖ref i‖ ≤ 3 := by
  have hs := ref_norm_sq i
  have h₁ : (3:ℝ) ≤ qint (lattice i).1 (lattice i).2 := by exact_mod_cast (lattice_radius i).1
  have h₂ : (qint (lattice i).1 (lattice i).2 : ℝ) ≤ 9 := by exact_mod_cast (lattice_radius i).2
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp (by linarith)
  · exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)

theorem ref_separation {i j : Pt} (h : i≠j) :
    ‖ref j-ref i‖=1 ∨ Real.sqrt 3 ≤ ‖ref j-ref i‖ := by
  rcases lattice_separation i j h with hs|hs
  · exact Or.inl (ref_unit hs)
  · apply Or.inr
    have hs' : (3:ℝ) ≤ qdiff i j := by exact_mod_cast hs
    have hd := ref_gap_sq i j
    rw [norm_sub_rev] at hd
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
      (by linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

theorem ref_center : ∑ i : Pt, ref i = 0 := by
  have h₁ : (∑ i : Pt, (((lattice i).1 : ℤ):ℝ)) = 0 := by exact_mod_cast lattice_center_re
  have h₂ : (∑ i : Pt, (((lattice i).2 : ℤ):ℝ)) = 0 := by exact_mod_cast lattice_center_im
  apply Complex.ext
  · simp [ref,embed,Finset.sum_add_distrib,←Finset.sum_div,h₁,h₂]
  · simp [ref,embed,←Finset.sum_div,←Finset.sum_mul,h₂]

#print axioms edge_growth
#print axioms lattice_separation
#print axioms ref_center

end
end Flock
