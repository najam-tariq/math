import NT.Optimization.InfiniteReflections.ReflectionFrames
import NT.Optimization.InfiniteReflections.NearBlocks

namespace GaoHan
open Set
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

def pairSpin (j : Slot) : O := reflectionFrame 0 * reflectionFrame j

def alternate (j : Slot) (n : ℕ) : Slot := if n % 2=0 then 0 else j

@[simp] theorem alternate_even (j : Slot) (n : ℕ) : alternate j (2*n)=0 := by
  unfold alternate
  rw [if_pos (by omega)]

@[simp] theorem alternate_odd (j : Slot) (n : ℕ) : alternate j (2*n+1)=j := by
  unfold alternate
  rw [if_neg (by omega)]

theorem alternate_nonbacktrack {j : Slot} (hj : j≠0) : nonbacktracking (alternate j) := by
  intro n
  by_cases he : n%2=0
  · have hon : (n+1)%2≠0 := by omega
    simp [alternate,he,hon,hj]
  · have hon : (n+1)%2=0 := by omega
    simp [alternate,he,hon,Ne.symm hj]

theorem alternate_finish (j : Slot) (n : ℕ) :
    frame (alternate j) (2*n)=(pairSpin j)^n := by
  induction n with
  | zero => simp [frame]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,frame,frame,alternate_odd,alternate_even,ih]
    simp [pairSpin,pow_succ,mul_assoc]

theorem alternate_vertex (j : Slot) (n : ℕ) :
    (pairSpin j)^n • vertices j=tetra (alternate j) (2*n) j := by
  rw [tetra_is_frame,alternate_finish]

theorem pairSpin_orbit_injective {j : Slot} (hj : j≠0) :
    Function.Injective (fun n : ℕ=>(pairSpin j)^n • vertices j) := by
  have hne (n m : ℕ) (hnm : n < m) :
      (pairSpin j)^n • vertices j≠(pairSpin j)^m • vertices j := by
    rw [alternate_vertex,alternate_vertex]
    obtain ⟨r,hr⟩ : ∃ r, m=r+1 := ⟨m-1,by omega⟩
    rw [hr,show 2*(r+1)=2*r+1+1 by omega]
    have hnew : tetra (alternate j) (2*r+1+1) j=newVertex (alternate j) (2*r+1) := by
      rw [newVertex,alternate_odd]
    rw [hnew]
    exact Ne.symm (newVertex_ne_earlier (alternate_nonbacktrack hj) (2*r+1) (2*n)
      (by omega) j)
  intro n m he
  rcases lt_trichotomy n m with h|h|h
  · exact (hne n m h he).elim
  · exact h
  · exact (hne m n h he.symm).elim

theorem pairSpin_fixes {j k : Slot} (h₀ : k≠0) (h₁ : k≠j) :
    pairSpin j • vertices k=vertices k := by
  unfold pairSpin
  calc
    _ = reflectionFrame 0 • (reflectionFrame j • vertices k) :=
      SemigroupAction.mul_smul (reflectionFrame 0) (reflectionFrame j) (vertices k)
    _ = reflectionFrame 0 • vertices k := congrArg (fun x : E=>reflectionFrame 0 • x) (reflection_retains h₁)
    _ = _ := reflection_retains h₀

def axisA : E := vertices 2
def axisB : E := vertices 1
def spinA : O := pairSpin 1
def spinB : O := pairSpin 2

theorem axisA_unit : ‖axisA‖=1 := by
  have h := initial_regular 2 2
  rw [if_pos rfl,real_inner_self_eq_norm_sq] at h
  change ‖vertices 2‖=1
  nlinarith [norm_nonneg (vertices 2)]

theorem axisB_unit : ‖axisB‖=1 := by
  have h := initial_regular 1 1
  rw [if_pos rfl,real_inner_self_eq_norm_sq] at h
  change ‖vertices 1‖=1
  nlinarith [norm_nonneg (vertices 1)]

theorem axes_inner : inner ℝ axisA axisB=1/2 := by
  have h := initial_regular 2 1
  rwa [if_neg (by decide : (2:Slot)≠1)] at h

theorem spinA_fixes : spinA • axisA=axisA :=
  pairSpin_fixes (by decide : (2:Slot)≠0) (by decide : (2:Slot)≠1)

theorem spinB_fixes : spinB • axisB=axisB :=
  pairSpin_fixes (by decide : (1:Slot)≠0) (by decide : (1:Slot)≠2)

theorem spinA_orbit : Function.Injective (fun n : ℕ=>spinA^n • axisB) :=
  pairSpin_orbit_injective (by decide : (1:Slot)≠0)

theorem spinB_orbit : Function.Injective (fun n : ℕ=>spinB^n • axisA) :=
  pairSpin_orbit_injective (by decide : (2:Slot)≠0)

theorem tetrahedral_blocks_omit {z : E} (hz : ‖z‖=1)
    (N : ℕ) {U : Set O} (hU : U∈𝓝 (1:O)) :
    ∃ k≥N, ∃ l≥N, spinA^k∈U ∧ spinB^l∈U ∧
      (z∉ (fun x : E => (spinA^k*spinB^l) • x) '' (axisCircle axisA∪axisCircle axisB) ∨
       z∉ (fun x : E => (spinB^l*spinA^k) • x) '' (axisCircle axisA∪axisCircle axisB)) :=
  near_blocks_omit frame_inner (by simp [finrank_euclideanSpace_fin])
    spinA spinB axisA_unit axisB_unit hz axes_inner spinA_fixes spinB_fixes
    spinA_orbit spinB_orbit N hU

#print axioms tetrahedral_blocks_omit

end
end GaoHan
