import NT.QuantumInformation.BellInjection.QuantumNorms

open Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma blockDiagonal_mulVec_slice (M : B→Matrix A A ℂ) (f : A×B→ℂ) (a : A) (b : B) :
    (Matrix.blockDiagonal M *ᵥ f) (a,b)=(M b *ᵥ (fun x => f (x,b))) a := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.blockDiagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma euclideanSize_slices_sq (f : A×B→ℂ) :
    euclideanSize f^2=∑ b : B,euclideanSize (fun a : A => f (a,b))^2 := by
  simp_rw [euclideanSize_sq]
  rw [Fintype.sum_prod_type,Finset.sum_comm]

/-- The norm of a block diagonal operator is bounded by any common
upper bound on the genuine Euclidean operator norms of its blocks. -/
theorem opNorm_blockDiagonal_le (M : B→Matrix A A ℂ) {r : ℝ}
    (hr : 0≤r) (hM : ∀ b,‖M b‖≤r) : ‖Matrix.blockDiagonal M‖≤r := by
  apply opNorm_le_of_size_mulVec _ hr
  intro f
  apply (sq_le_sq₀ (euclideanSize_nonneg _) (mul_nonneg hr (euclideanSize_nonneg _))).mp
  rw [mul_pow,euclideanSize_slices_sq,euclideanSize_slices_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  simp_rw [blockDiagonal_mulVec_slice]
  have hh := (euclideanSize_mulVec (M b) (fun a => f (a,b))).trans
    (mul_le_mul_of_nonneg_right (hM b) (euclideanSize_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (euclideanSize_nonneg _) hh 2

lemma trace_mul_traceOutRight (W : Matrix A A ℂ) (M : Matrix (A×B) (A×B) ℂ) :
    Matrix.trace (W*traceOutRight M)=
      Matrix.trace (Matrix.blockDiagonal (fun _ : B => W)*M) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,traceOutRight,Finset.mul_sum]
  exact Finset.sum_comm

/-- Partial trace is contractive for the dual trace-norm bound: the
test operator on the retained space is tensored with the identity. -/
theorem TraceBound.traceOutRight {M : Matrix (A×B) (A×B) ℂ} {r : ℝ} (h : TraceBound M r) :
    TraceBound (FastScramblers.traceOutRight M) r := by
  intro W hW
  rw [trace_mul_traceOutRight]
  exact h _ (opNorm_blockDiagonal_le _ zero_le_one (fun _ => hW))

/-- Reordering a finite orthonormal coordinate basis preserves its
operator norm. -/
lemma opNorm_reindex {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X≃Y) (M : Matrix Y Y ℂ) : ‖M.submatrix e e‖≤‖M‖ := by
  apply opNorm_le_of_size_mulVec _ (norm_nonneg _)
  intro a
  have h := euclideanSize_mulVec M (a ∘ e.symm)
  have he : euclideanSize (a ∘ e.symm)=euclideanSize a := by
    apply (sq_eq_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
    simp only [euclideanSize_sq,Function.comp_apply]
    exact e.symm.sum_comp (fun x : X => ‖a x‖^2)
  have hm : M.submatrix e e *ᵥ a = (M *ᵥ (a ∘ e.symm)) ∘ e := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,Function.comp_apply]
    calc
      _ = ∑ z : X,M (e x) (e z)*a (e.symm (e z)) := by simp
      _ = _ := e.sum_comp (fun y => M (e x) y*a (e.symm y))
  have hf (b : Y→ℂ) : euclideanSize (b ∘ e)=euclideanSize b := by
    apply (sq_eq_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
    simp only [euclideanSize_sq,Function.comp_apply]
    exact e.sum_comp (fun y : Y => ‖b y‖^2)
  rw [hm,hf]
  exact he ▸ h

lemma TraceBound.reindex {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X≃Y) {M : Matrix Y Y ℂ} {r : ℝ} (h : TraceBound M r) :
    TraceBound (M.submatrix e e) r := by
  intro W hW
  have hnorm : ‖W.submatrix e.symm e.symm‖≤1 := (opNorm_reindex e.symm W).trans hW
  have he : Matrix.trace (W*M.submatrix e e)=Matrix.trace (W.submatrix e.symm e.symm*M) := by
    have hm : W*M.submatrix e e=(W.submatrix e.symm e.symm*M).submatrix e e := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      symm
      rw [← e.sum_comp (fun z => W (e.symm (e x)) (e.symm z)*M z (e y))]
      simp
    rw [hm]
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply] using
      (e.sum_comp fun z => (W.submatrix e.symm e.symm*M) z z)
  rw [he]
  exact h _ hnorm

theorem TraceBound.traceOutLeft {M : Matrix (A×B) (A×B) ℂ} {r : ℝ} (h : TraceBound M r) :
    TraceBound (FastScramblers.traceOutLeft M) r := by
  let e : B×A≃A×B := Equiv.prodComm B A
  have hh := (h.reindex e).traceOutRight
  exact hh

lemma traceOutRight_sum {I : Type*} (S : Finset I) (M : I→Matrix (A×B) (A×B) ℂ) :
    traceOutRight (∑ i∈S,M i)=∑ i∈S,traceOutRight (M i) := by
  ext a a'
  simp only [traceOutRight,Matrix.sum_apply]
  exact Finset.sum_comm

lemma traceOutRight_smul (z : ℂ) (M : Matrix (A×B) (A×B) ℂ) :
    traceOutRight (z • M)=z • traceOutRight M := by
  ext a a'
  simp only [traceOutRight,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

lemma traceOutRight_sub (M N : Matrix (A×B) (A×B) ℂ) :
    traceOutRight (M-N)=traceOutRight M-traceOutRight N := by
  ext a a'
  simp only [traceOutRight,Matrix.sub_apply,Finset.sum_sub_distrib]

#print axioms opNorm_blockDiagonal_le
#print axioms TraceBound.traceOutRight
#print axioms TraceBound.traceOutLeft

end
end FastScramblers
