import NT.Optimization.InfiniteReflections.Geometry
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

namespace GaoHan

open Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

abbrev M := Matrix Slot Slot ℝ
abbrev O := Matrix.orthogonalGroup Slot ℝ

theorem real_dot_eq_inner (x y : E) :
    dotProduct (WithLp.ofLp x) (WithLp.ofLp y)=inner ℝ x y := by
  change (∑ i : Slot, x i*y i) = ∑ i : Slot,inner ℝ (x i) (y i)
  refine Finset.sum_congr rfl (fun i _=> ?_)
  change x i*y i=y i*x i
  exact mul_comm ..

instance frameAction : MulAction O E where
  smul A x := WithLp.toLp 2 (A.val.mulVec (WithLp.ofLp x))
  one_smul x := by
    change WithLp.toLp 2 ((1:M).mulVec (WithLp.ofLp x))=x
    rw [one_mulVec]
  mul_smul A B x := by
    change WithLp.toLp 2 ((A.val*B.val).mulVec (WithLp.ofLp x))=
      WithLp.toLp 2 (A.val.mulVec (B.val.mulVec (WithLp.ofLp x)))
    rw [mulVec_mulVec]

theorem frame_action_coords (A : O) (x : E) :
    WithLp.ofLp (A • x)=A.val.mulVec (WithLp.ofLp x) := rfl

theorem frame_inner (A : O) (x y : E) :
    inner ℝ (A • x) (A • y)=inner ℝ x y := by
  have hA : A.val.transpose*A.val=1 := (Matrix.mem_orthogonalGroup_iff' Slot ℝ).mp A.property
  simp only [←real_dot_eq_inner,frame_action_coords,dotProduct_mulVec,←mulVec_transpose,
    mulVec_mulVec,hA,one_mulVec]

theorem frame_continuous : Continuous (fun z : O×E=>z.1 • z.2) := by
  change Continuous (fun z : O×E=>WithLp.toLp 2
    (z.1.val.mulVec (WithLp.ofLp z.2)))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  change Continuous (fun z : O×E=>∑ j : Slot,z.1.val i j * z.2 j)
  refine continuous_finset_sum _ (fun j _=> ?_)
  have h₁ : Continuous (fun z : O×E=>z.1.val i j) :=
    (continuous_apply_apply i j).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous (fun z : O×E=>z.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_snd
  exact h₁.mul h₂

theorem frame_entry_le (A : O) (i j : Slot) : |A.val i j|≤1 := by
  have hA : A.val.transpose*A.val=1 := (Matrix.mem_orthogonalGroup_iff' Slot ℝ).mp A.property
  have h := congrArg (fun x : M=>x j j) hA
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at h
  have hle : A.val i j * A.val i j ≤ ∑ k : Slot,A.val k j*A.val k j :=
    Finset.single_le_sum (f:=fun k=>A.val k j*A.val k j)
      (fun k _=>mul_self_nonneg _) (Finset.mem_univ i)
  rw [h] at hle
  exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)

theorem frame_set_closed : IsClosed (Matrix.orthogonalGroup Slot ℝ : Set M) :=
  isClosed_unitary

theorem frame_set_compact : IsCompact (Matrix.orthogonalGroup Slot ℝ : Set M) := by
  refine (isCompact_closedBall (0:M) 1).of_isClosed_subset frame_set_closed ?_
  intro A hA
  rw [mem_closedBall,dist_zero_right]
  change ‖A‖≤1
  change ‖(fun i : Slot=>A i)‖≤1
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro j
  change ‖A i j‖≤1
  simpa only [Real.norm_eq_abs] using frame_entry_le ⟨A,hA⟩ i j

instance frameCompact : CompactSpace O := isCompact_iff_compactSpace.1 frame_set_compact

#print axioms frame_inner
#print axioms frame_set_compact

end
end GaoHan
