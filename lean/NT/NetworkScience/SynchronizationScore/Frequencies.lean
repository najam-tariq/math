import NT.NetworkScience.SynchronizationScore.Flow

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

def explicitFrequency (h k : ℕ) : Vertex h k→ℝ
  | .inl _ => 0
  | .inr (_,i) => pathForce k (i.val+1)-pathForce k i.val

theorem pathVertex_inside (h k : ℕ) (a : Fin (2^h)) (i : Fin (pathLength k-1)) :
    pathVertex (k:=k) a (i.val+1)=Sum.inr (a,i) := by
  have hi : i.val+1<pathLength k := by have hi:=i.isLt; omega
  unfold pathVertex
  rw [if_neg (by omega),dif_pos hi]
  rfl

/-- Finite integration by parts with the two zero end flows. -/
theorem path_pairing (h k : ℕ) (a : Fin (2^h)) (p : Vertex h k→ℝ) :
    (∑ j : Fin (pathLength k),pathForce k j.val*(p (pathVertex a j.val)-p (pathVertex a (j.val+1)))) =
    ∑ i : Fin (pathLength k-1),
      (pathForce k (i.val+1)-pathForce k i.val)*p (Sum.inr (a,i)) := by
  let g (j : ℕ) := p (pathVertex a j)
  let f := pathForce k
  change (∑ j : Fin (pathLength k),f j.val*(g j.val-g (j.val+1)))=_
  rw [Fin.sum_univ_eq_sum_range (fun j=>f j*(g j-g (j+1))) (pathLength k)]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have he : pathLength k=(pathLength k-1)+1 := by have hp:=pathLength_pos k; omega
  conv_lhs =>
    rw [he]
  rw [Finset.sum_range_succ' (fun j=>f j*g j),
    Finset.sum_range_succ (fun j=>f j*g (j+1))]
  have h0 : f 0=0 := pathForce_zero k
  have hlast : f (pathLength k-1)=0 := pathForce_last k
  simp only [h0,hlast,zero_mul,add_zero,←Finset.sum_sub_distrib,←sub_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun j=>(f (j+1)-f j)*g (j+1)) (pathLength k-1)]
  apply Finset.sum_congr rfl
  intro j _
  simp [g,f,pathVertex_inside]

theorem explicitFrequency_pairing (h k : ℕ) (p : Vertex h k→ℝ) :
    (∑ v,p v*explicitFrequency h k v) =
    ∑ e,nonlinearFlow h k e*drop tail head p e := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [explicitFrequency,mul_zero,Finset.sum_const_zero,zero_add]
  change (∑ a : Fin (2^h) × Fin (pathLength k-1),
      p (Sum.inr a)*(pathForce k (a.2.val+1)-pathForce k a.2.val))=
    (∑ z : Unit,nonlinearFlow h k bridge*drop tail head p bridge) +
    ((∑ e : Bool×Link h,nonlinearFlow h k (treeArc e.1 e.2)*drop tail head p (treeArc e.1 e.2))+
    (∑ e : Fin (2^h)×Fin (pathLength k),
      nonlinearFlow h k (pathArc e.1 e.2)*drop tail head p (pathArc e.1 e.2)))
  simp only [nonlinearFlow_on_bridge,nonlinearFlow_on_tree,nonlinearFlow_on_path,zero_mul,
    Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have he := path_pairing h k a p
  simp only [mul_comm (p _) _]
  exact he.symm

theorem omega_explicit (h k : ℕ) : omega h k=explicitFrequency h k := by
  funext w
  let p : Vertex h k→ℝ := spike w 1
  have h₁ := incidence_pairing tail head p (nonlinearFlow h k)
  have h₂ := explicitFrequency_pairing h k p
  have he := h₁.trans h₂.symm
  simpa [p,spike,omega,ite_mul] using he

theorem omega_bounded (h k : ℕ) (v : Vertex h k) :
    |omega h k v| ≤ (1+Real.sqrt 3)/2 := by
  rw [omega_explicit]
  rcases v with t|⟨a,j⟩
  · change |(0:ℝ)|≤_
    have h := Real.sqrt_nonneg (3:ℝ)
    rw [abs_zero]
    linarith only [h]
  · have hj : j.val+1<pathLength k := by have hj:=j.isLt; omega
    have h₁ := pathForce_bounds hj
    have h₂ := pathForce_bounds (by omega : j.val<pathLength k)
    apply abs_le.mpr
    change -((1+Real.sqrt 3)/2)≤pathForce k (j.val+1)-pathForce k j.val ∧
      pathForce k (j.val+1)-pathForce k j.val≤(1+Real.sqrt 3)/2
    exact ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩

theorem omega_strict_bound (h k : ℕ) (v : Vertex h k) :
    |omega h k v|<3/2 := by
  have hh := deficit_pos
  unfold deficit at hh
  exact (omega_bounded _ _ _).trans_lt (by linarith only [hh])

#print axioms omega_explicit
#print axioms omega_strict_bound
end
end DCB
