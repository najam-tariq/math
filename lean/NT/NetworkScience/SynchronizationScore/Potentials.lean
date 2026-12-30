import NT.NetworkScience.SynchronizationScore.Network
import NT.NetworkScience.SynchronizationScore.Operators

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

def inverseLevel (j : ℕ) : ℝ := (leaves j)⁻¹

theorem inverseLevel_succ (j : ℕ) : inverseLevel (j+1) = inverseLevel j/2 := by
  unfold inverseLevel leaves
  rw [pow_succ]
  field_simp

def treePotential (D : ℝ) (s : Bool) (d : ℕ) : ℝ :=
  if s then -D*(1-inverseLevel d) else D+D*(1-inverseLevel d)

def forcePrefix (k j : ℕ) : ℝ := ∑ i ∈ range j,pathForce k i

def pathLine (h k : ℕ) (j : ℕ) : ℝ :=
  treePotential (bridgeDrop h k) false h-forcePrefix k j+(j:ℝ)*bridgeDrop h k / leaves h

def truePhase (h k : ℕ) : Vertex h k→ℝ
  | .inl _ => 0
  | .inr (_,j) => phase k (j.val+1)

def linearPotential (h k : ℕ) : Vertex h k→ℝ
  | .inl (s,v) => treePotential (bridgeDrop h k) s v.1.val
  | .inr (_,j) => pathLine h k (j.val+1)

theorem truePhase_path (h k : ℕ) (a : Fin (2^h)) {j : ℕ} (hj : j≤pathLength k) :
    truePhase h k (pathVertex a j)=phase k j := by
  unfold pathVertex
  split
  · rename_i h₀; subst j; simp [truePhase,treeVertex,phase_zero]
  · rename_i h₀
    split
    · rename_i hi
      have he : j-1+1=j := by omega
      change phase k (j-1+1)=phase k j
      rw [he]
    · rename_i hi
      have he : j=pathLength k := by omega
      simpa [truePhase,treeVertex,he] using (phase_end k).symm

theorem truePhase_arc_bound (h k : ℕ) (v : Vertex h k) :
    -Real.pi/3≤truePhase h k v ∧ truePhase h k v≤0 := by
  rcases v with v|⟨a,j⟩
  · change -Real.pi/3≤(0:ℝ) ∧ (0:ℝ)≤0
    exact ⟨by linarith only [Real.pi_pos],le_refl _⟩
  · exact phase_in_arc k _

def nonlinearFlow (h k : ℕ) (e : Arc h k) : ℝ :=
  Real.sin (drop tail head (truePhase h k) e)

theorem nonlinearFlow_on_bridge (h k : ℕ) : nonlinearFlow h k bridge=0 := by
  simp [nonlinearFlow,drop,bridge,tail,head,root,treeVertex,truePhase]

theorem nonlinearFlow_on_tree (h k : ℕ) (s : Bool) (c : Link h) :
    nonlinearFlow h k (treeArc s c)=0 := by
  cases s <;> simp [nonlinearFlow,drop,treeArc,tail,head,treeVertex,truePhase]

theorem nonlinearFlow_on_path (h k : ℕ) (a : Fin (2^h)) (j : Fin (pathLength k)) :
    nonlinearFlow h k (pathArc a j)=pathForce k j.val := by
  change Real.sin (truePhase h k (pathVertex a j.val)-truePhase h k (pathVertex a (j.val+1)))=_
  rw [truePhase_path _ _ _ j.isLt.le,truePhase_path _ _ _ j.isLt]
  rfl

theorem pathLine_zero (h k : ℕ) :
    pathLine h k 0=treePotential (bridgeDrop h k) false h := by
  simp [pathLine,forcePrefix]

theorem pathLine_last (h k : ℕ) :
    pathLine h k (pathLength k)=treePotential (bridgeDrop h k) true h := by
  have hs : forcePrefix k (pathLength k)=k*deficit := pathForce_sum k
  have hI := bridgeDrop_identity h k
  unfold seriesR at hI
  unfold pathLine treePotential inverseLevel
  simp only [Bool.false_eq_true,if_false,if_true,hs,div_eq_mul_inv] at hI ⊢
  linarith only [hI]

theorem linearPotential_path (h k : ℕ) (a : Fin (2^h)) {j : ℕ} (hj : j≤pathLength k) :
    linearPotential h k (pathVertex a j)=pathLine h k j := by
  unfold pathVertex
  split
  · rename_i h₀; subst j
    exact (pathLine_zero h k).symm
  · rename_i h₀
    split
    · rename_i hi
      have he : j-1+1=j := by omega
      change pathLine h k (j-1+1)=pathLine h k j
      rw [he]
    · rename_i h'
      have he : j=pathLength k := by omega
      rw [he]
      exact (pathLine_last h k).symm

theorem linear_bridge (h k : ℕ) :
    drop tail head (linearPotential h k) bridge=bridgeDrop h k := by
  change treePotential (bridgeDrop h k) false 0-treePotential (bridgeDrop h k) true 0=_
  simp [treePotential,inverseLevel,leaves]

theorem linear_tree (h k : ℕ) (s : Bool) (c : Link h) :
    drop tail head (linearPotential h k) (treeArc s c)=
      -bridgeDrop h k*inverseLevel (c.1.val+1) := by
  cases s
  · change treePotential (bridgeDrop h k) false c.1.val-
      treePotential (bridgeDrop h k) false (c.1.val+1)=_
    simp [treePotential,inverseLevel_succ]
    ring
  · change treePotential (bridgeDrop h k) true (c.1.val+1)-
      treePotential (bridgeDrop h k) true c.1.val=_
    simp [treePotential,inverseLevel_succ]
    ring

theorem linear_path (h k : ℕ) (a : Fin (2^h)) (j : Fin (pathLength k)) :
    drop tail head (linearPotential h k) (pathArc a j)=
      pathForce k j.val-bridgeDrop h k/leaves h := by
  change linearPotential h k (pathVertex a j.val)-
    linearPotential h k (pathVertex a (j.val+1))=_
  rw [linearPotential_path _ _ _ j.isLt.le,linearPotential_path _ _ _ j.isLt]
  unfold pathLine forcePrefix
  rw [sum_range_succ,Nat.cast_succ]
  ring

def linearFlow (h k : ℕ) := drop tail head (linearPotential h k)
def circulation (h k : ℕ) : Arc h k→ℝ := linearFlow h k-nonlinearFlow h k

theorem circulation_bridge (h k : ℕ) : circulation h k bridge=bridgeDrop h k := by
  change drop tail head (linearPotential h k) bridge-nonlinearFlow h k bridge=_
  rw [linear_bridge,nonlinearFlow_on_bridge,sub_zero]

theorem circulation_tree (h k : ℕ) (s : Bool) (c : Link h) :
    circulation h k (treeArc s c)= -bridgeDrop h k*inverseLevel (c.1.val+1) := by
  change drop tail head (linearPotential h k) (treeArc s c)-nonlinearFlow h k (treeArc s c)=_
  rw [linear_tree,nonlinearFlow_on_tree,sub_zero]

theorem circulation_path (h k : ℕ) (a : Fin (2^h)) (j : Fin (pathLength k)) :
    circulation h k (pathArc a j)= -bridgeDrop h k/leaves h := by
  change drop tail head (linearPotential h k) (pathArc a j)-nonlinearFlow h k (pathArc a j)=_
  rw [linear_path,nonlinearFlow_on_path]
  ring

#print axioms linear_bridge
#print axioms linear_path
#print axioms pathLine_last

end
end DCB
