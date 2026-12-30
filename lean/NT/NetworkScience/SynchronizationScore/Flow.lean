import NT.NetworkScience.SynchronizationScore.Potentials
import Mathlib.Logic.Equiv.Fin.Basic

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

/-- Each parent has exactly two children. The finite sum identity is
by quotient and remainder on the child labels, not a symmetry assumption. -/
theorem sum_parents (d : ℕ) (f : Fin (2^d)→ℝ) :
    (∑ j : Fin (2^(d+1)), f ⟨j.val/2, by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      exact j.isLt.trans_le (pow_succ _ _).le⟩)=2*∑ i, f i := by
  let e : Fin (2^d)×Fin 2 ≃ Fin (2^(d+1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ _ _).symm)
  have he (x : Fin (2^d)×Fin 2) : (e x).val/2=x.1.val := by
    change (x.2.val+2*x.1.val)/2=x.1.val
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt x.2.isLt,zero_add]
  have h := Fintype.sum_equiv e (fun x => f x.1)
    (fun j : Fin (2^(d+1)) => f ⟨j.val/2, by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      exact j.isLt.trans_le (pow_succ _ _).le⟩)
    (fun x => congrArg f (Fin.ext (he x).symm))
  rw [←h,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

def layerMean (h k : ℕ) (p : Vertex h k→ℝ) (s : Bool) (d : ℕ) : ℝ :=
  if hd : d≤h then
    inverseLevel d * ∑ a : Fin (2^d),p (treeVertex s ⟨⟨d,by omega⟩,a⟩)
  else 0

theorem layerMean_zero (h k : ℕ) (p : Vertex h k→ℝ) (s : Bool) :
    layerMean h k p s 0=p (root h k s) := by
  simp [layerMean,inverseLevel,leaves,root,rootLayer]

theorem layerMean_leaf (h k : ℕ) (p : Vertex h k→ℝ) (s : Bool) :
    layerMean h k p s h=inverseLevel h*∑ a : Fin (2^h), p (treeVertex s (leafLayer h a)) := by
  rw [layerMean,dif_pos (le_refl h)]
  rfl

private theorem layer_drop_left (h k : ℕ) (p : Vertex h k→ℝ) (d : Fin h) :
    inverseLevel (d.val+1) * (∑ a : Fin (2^(d.val+1)),drop tail head p (treeArc false ⟨d,a⟩)) =
      layerMean h k p false d.val-layerMean h k p false (d.val+1) := by
  let f : Fin (2^d.val)→ℝ := fun j => p (treeVertex false (⟨⟨d.val,by have hd:=d.isLt; omega⟩,j⟩ : Layer h))
  let g : Fin (2^(d.val+1))→ℝ := fun j => p (treeVertex false (childLayer ⟨d,j⟩))
  have hp : (d:ℕ)≤h := d.isLt.le
  have hs : d.val+1≤h := d.isLt
  have hleft : layerMean h k p false d.val=inverseLevel d.val*∑a,f a := by
    simp [layerMean,hp,f]
  have hright : layerMean h k p false (d.val+1)=inverseLevel (d.val+1)*∑a,g a := by
    simp [layerMean,hs,g,childLayer]
  rw [hleft,hright]
  change inverseLevel (d.val+1)*(∑a : Fin (2^(d.val+1)), (f ⟨a.val/2, _⟩-g a))=_
  rw [Finset.sum_sub_distrib,sum_parents,inverseLevel_succ]
  ring

private theorem layer_drop_right (h k : ℕ) (p : Vertex h k→ℝ) (d : Fin h) :
    inverseLevel (d.val+1) * (∑ a : Fin (2^(d.val+1)),drop tail head p (treeArc true ⟨d,a⟩)) =
      layerMean h k p true (d.val+1)-layerMean h k p true d.val := by
  let f : Fin (2^d.val)→ℝ := fun j => p (treeVertex true (⟨⟨d.val,by have hd:=d.isLt; omega⟩,j⟩ : Layer h))
  let g : Fin (2^(d.val+1))→ℝ := fun j => p (treeVertex true (childLayer ⟨d,j⟩))
  have hp : (d:ℕ)≤h := d.isLt.le
  have hs : d.val+1≤h := d.isLt
  have hleft : layerMean h k p true d.val=inverseLevel d.val*∑a,f a := by
    simp [layerMean,hp,f]
  have hright : layerMean h k p true (d.val+1)=inverseLevel (d.val+1)*∑a,g a := by
    simp [layerMean,hs,g,childLayer]
  rw [hleft,hright]
  change inverseLevel (d.val+1)*(∑a : Fin (2^(d.val+1)), (g a-f ⟨a.val/2, _⟩))=_
  rw [Finset.sum_sub_distrib,sum_parents,inverseLevel_succ]
  ring

private theorem tree_work_left (h k : ℕ) (p : Vertex h k→ℝ) :
    (∑ c : Link h, circulation h k (treeArc false c) * drop tail head p (treeArc false c)) =
      -bridgeDrop h k*(layerMean h k p false 0-layerMean h k p false h) := by
  rw [Fintype.sum_sigma]
  simp_rw [circulation_tree]
  trans (∑ d : Fin h,-bridgeDrop h k*(layerMean h k p false d.val-layerMean h k p false (d.val+1)))
  · apply Finset.sum_congr rfl
    intro d _
    have he := congrArg (fun z : ℝ => -bridgeDrop h k*z) (layer_drop_left h k p d)
    change -bridgeDrop h k * (inverseLevel (d.val+1) *
       ∑ a : Fin (2^(d.val+1)),drop tail head p (treeArc false ⟨d,a⟩)) = _ at he
    rw [← mul_assoc,Finset.mul_sum] at he
    exact he
  · rw [← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i=>layerMean h k p false i-layerMean h k p false (i+1)) h,
      Finset.sum_range_sub']

private theorem tree_work_right (h k : ℕ) (p : Vertex h k→ℝ) :
    (∑ c : Link h,circulation h k (treeArc true c) * drop tail head p (treeArc true c)) =
      -bridgeDrop h k*(layerMean h k p true h-layerMean h k p true 0) := by
  rw [Fintype.sum_sigma]
  simp_rw [circulation_tree]
  trans (∑ d : Fin h,-bridgeDrop h k*(layerMean h k p true (d.val+1)-layerMean h k p true d.val))
  · apply Finset.sum_congr rfl
    intro d _
    have he := congrArg (fun z : ℝ => -bridgeDrop h k*z) (layer_drop_right h k p d)
    change -bridgeDrop h k * (inverseLevel (d.val+1) *
       ∑ a : Fin (2^(d.val+1)),drop tail head p (treeArc true ⟨d,a⟩)) = _ at he
    rw [← mul_assoc,Finset.mul_sum] at he
    exact he
  · rw [← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i=>layerMean h k p true (i+1)-layerMean h k p true i) h,
      Finset.sum_range_sub]

private theorem sum_path_drops (h k : ℕ) (p : Vertex h k→ℝ) (a : Fin (2^h)) :
    (∑ j : Fin (pathLength k),drop tail head p (pathArc a j)) =
      p (treeVertex false (leafLayer h a))-p (treeVertex true (leafLayer h a)) := by
  change (∑ j : Fin (pathLength k),(p (pathVertex a j.val)-p (pathVertex a (j.val+1))))=_
  rw [Fin.sum_univ_eq_sum_range (fun j=>p (pathVertex a j)-p (pathVertex a (j+1))) (pathLength k),Finset.sum_range_sub']
  have hh := (pathLength_pos k).ne'
  simp [pathVertex,hh]

private theorem paths_work (h k : ℕ) (p : Vertex h k→ℝ) :
    (∑ a : Fin (2^h),∑ j : Fin (pathLength k),
      circulation h k (pathArc a j)*drop tail head p (pathArc a j)) =
      -bridgeDrop h k*(layerMean h k p false h-layerMean h k p true h) := by
  simp_rw [circulation_path,←Finset.mul_sum,sum_path_drops]
  rw [Finset.sum_sub_distrib,layerMean_leaf,layerMean_leaf]
  unfold inverseLevel
  ring

/-- Exact divergence, checked by cancellation against every vertex
potential. The two trees telescope by averaging, and each added path
telescopes between its matching leaves. -/
theorem circulation_div_zero (h k : ℕ) :
    divFlow tail head (circulation h k)=0 := by
  apply divFlow_zero
  intro p
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ u : Unit,circulation h k (bridge (h:=h) (k:=k))*drop tail head p bridge) +
    ((∑ s : Bool,∑ c : Link h,circulation h k (treeArc s c)*drop tail head p (treeArc s c))+
    (∑ a : Fin (2^h),∑ j : Fin (pathLength k),
      circulation h k (pathArc a j)*drop tail head p (pathArc a j)))=0
  simp only [Fintype.sum_unique,Fintype.sum_bool,circulation_bridge,tree_work_left,tree_work_right,paths_work,
    layerMean_zero]
  change bridgeDrop h k*(p (root h k false)-p (root h k true)) + _=_
  ring

def omega (h k : ℕ) := divFlow tail head (nonlinearFlow h k)

theorem witness_laplace (h k : ℕ) : laplace tail head (linearPotential h k)=omega h k := by
  have h := circulation_div_zero h k
  unfold circulation at h
  rw [divFlow_sub] at h
  exact sub_eq_zero.mp h

#print axioms circulation_div_zero
#print axioms witness_laplace

end
end DCB
