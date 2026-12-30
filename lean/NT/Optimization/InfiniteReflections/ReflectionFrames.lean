import NT.Optimization.InfiniteReflections.OrthogonalFrames

namespace GaoHan
open Finset Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise

noncomputable section

def wings (i : Slot) : E := ∑ j∈otherSlots i, vertices j

def faceNormal (i : Slot) : E := vertices i-(1/3:ℝ) • wings i

theorem wings_inner (i j : Slot) :
    inner ℝ (wings i) (vertices j) = (if i=j then 1 else 3/2) := by
  have hcard : (otherSlots i).card=2 := by simp [otherSlots,card_erase_of_mem (mem_univ i)]
  unfold wings
  rw [sum_inner]
  by_cases hj : i=j
  · subst j
    rw [if_pos rfl]
    calc
      _ = ∑ _k∈otherSlots i, (1/2:ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [initial_regular,if_neg (Finset.mem_erase.mp hk).1]
      _ = _ := by norm_num [hcard]
  · rw [if_neg hj]
    have hj' : j∈otherSlots i := by simp [otherSlots,Ne.symm hj]
    calc
      _ = ∑ k∈otherSlots i, ((1/2:ℝ)+(if k=j then 1/2 else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [initial_regular]
        by_cases h : k=j <;> norm_num [h]
      _ = _ := by norm_num [sum_add_distrib,hcard,hj']

theorem normal_inner (i j : Slot) :
    inner ℝ (faceNormal i) (vertices j)=(if i=j then (2/3:ℝ) else 0) := by
  unfold faceNormal
  rw [inner_sub_left,real_inner_smul_left,wings_inner,initial_regular]
  split_ifs <;> norm_num

theorem normal_inner_self (i : Slot) :
    inner ℝ (faceNormal i) (faceNormal i)=2/3 := by
  have hwing : inner ℝ (faceNormal i) (wings i)=0 := by
    unfold wings
    rw [inner_sum]
    apply sum_eq_zero
    intro j hj
    rw [normal_inner,if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
  conv_lhs => rhs; unfold faceNormal
  rw [inner_sub_right, real_inner_smul_right,normal_inner,if_pos rfl,hwing,mul_zero,sub_zero]

def outer (i : Slot) : M :=
  Matrix.vecMulVec (WithLp.ofLp (faceNormal i)) (WithLp.ofLp (faceNormal i))

theorem outer_square (i : Slot) : outer i*outer i=(2/3:ℝ) • outer i := by
  unfold outer
  rw [vecMulVec_mul_vecMulVec,real_dot_eq_inner,normal_inner_self]
  apply Matrix.ext
  intro j k
  simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply]
  ring

def reflectionFrame (i : Slot) : O :=
  ⟨1-(3:ℝ) • outer i, by
    apply (Matrix.mem_orthogonalGroup_iff' Slot ℝ).mpr
    rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul]
    have hs : (outer i).transpose=outer i := by unfold outer; exact transpose_vecMulVec _ _
    rw [hs]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,outer_square,smul_smul]
    norm_num
    module⟩

theorem reflection_action (i : Slot) (x : E) :
    reflectionFrame i • x=x-(3*inner ℝ (faceNormal i) x) • faceNormal i := by
  apply (WithLp.equiv 2 (Slot→ℝ)).injective
  change (WithLp.ofLp (reflectionFrame i • x))=
    WithLp.ofLp (x-(3*inner ℝ (faceNormal i) x) • faceNormal i)
  rw [frame_action_coords]
  simp only [reflectionFrame,sub_mulVec,one_mulVec,smul_mulVec,outer,
    vecMulVec_mulVec,real_dot_eq_inner]
  funext j
  change (x j - 3 * ((faceNormal i) j * inner ℝ (faceNormal i) x))=
    x j - (3*inner ℝ (faceNormal i) x) * (faceNormal i) j
  ring

theorem reflection_retains {i j : Slot} (hij : j≠i) :
    reflectionFrame i • vertices j=vertices j := by
  rw [reflection_action,normal_inner,if_neg (Ne.symm hij),mul_zero,zero_smul,sub_zero]

theorem reflection_moves (i : Slot) :
    reflectionFrame i • vertices i=reflectVertex vertices i := by
  rw [reflection_action,normal_inner,if_pos rfl]
  unfold faceNormal reflectVertex wings
  module

theorem frame_add (A : O) (x y : E) : A • (x+y)=A • x + A • y := by
  apply (WithLp.equiv 2 (Slot→ℝ)).injective
  change WithLp.ofLp (A • (x+y)) = WithLp.ofLp (A • x) + WithLp.ofLp (A • y)
  simp only [frame_action_coords]
  exact Matrix.mulVec_add _ _ _

theorem frame_smul (A : O) (b : ℝ) (x : E) : A • (b • x)=b • (A • x) := by
  apply (WithLp.equiv 2 (Slot→ℝ)).injective
  change WithLp.ofLp (A • (b • x)) = b • WithLp.ofLp (A • x)
  simp only [frame_action_coords]
  exact Matrix.mulVec_smul _ _ _

theorem frame_zero (A : O) : A • (0:E)=0 := by
  apply (WithLp.equiv 2 (Slot→ℝ)).injective
  change WithLp.ofLp (A • (0:E))=0
  simp only [frame_action_coords]
  exact Matrix.mulVec_zero _

theorem frame_sum {α : Type*} (A : O) (s : Finset α) (p : α→E) :
    A • (∑ j∈s,p j)=∑ j∈s, A • p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frame_zero]
  | @insert a s ha ih => simp [ha,frame_add,ih]

theorem frame_neg (A : O) (x : E) : A • (-x)=-(A • x) := by
  simpa only [neg_one_smul] using frame_smul A (-1) x

theorem frame_reflect (A : O) (p : Slot→E) (i : Slot) :
    reflectVertex (fun j=>A • p j) i=A • reflectVertex p i := by
  simp only [reflectVertex,frame_add,frame_smul,frame_sum,frame_neg]

def frame (w : Word) : ℕ→O
  | 0 => 1
  | n+1 => frame w n * reflectionFrame (w n)

theorem tetra_is_frame (w : Word) (n : ℕ) (i : Slot) :
    tetra w n i=frame w n • vertices i := by
  induction n generalizing i with
  | zero => rw [zero_tetra]; exact (one_smul O (vertices i)).symm
  | succ n ih =>
    by_cases he : i=w n
    · subst i
      rw [show tetra w (n+1) (w n)=newVertex w n from rfl,tetra_move]
      have h : tetra w n=(fun j=>frame w n • vertices j) := funext ih
      rw [h,frame_reflect,frame]
      calc
        frame w n • reflectVertex vertices (w n)
            = frame w n • (reflectionFrame (w n) • vertices (w n)) :=
          congrArg (fun x : E => frame w n • x) (reflection_moves (w n)).symm
        _ = (frame w n * reflectionFrame (w n)) • vertices (w n) :=
          (SemigroupAction.mul_smul (frame w n) (reflectionFrame (w n)) (vertices (w n))).symm
    · rw [tetra_retained w n he,ih i,frame]
      calc
        frame w n • vertices i = frame w n • (reflectionFrame (w n) • vertices i) :=
          congrArg (fun x : E => frame w n • x) (reflection_retains he).symm
        _ = (frame w n*reflectionFrame (w n)) • vertices i :=
          (SemigroupAction.mul_smul (frame w n) (reflectionFrame (w n)) (vertices i)).symm

end
end GaoHan
