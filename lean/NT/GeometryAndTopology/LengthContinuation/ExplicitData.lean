import NT.GeometryAndTopology.LengthContinuation.ProjectivePath
import NT.GeometryAndTopology.LengthContinuation.LengthChart

namespace FGLength

open Complex Matrix Set
open scoped MatrixGroups

noncomputable section

def d5 : ℝ := Real.sqrt 5
def ev : ℝ := (3+d5)/2
def bb₀ : ℝ := 3*(d5-1)/(2*d5)
def bb₁ : ℝ := 2/d5
def bb₂ : ℝ := 3*(d5+1)/(2*d5)

theorem d5_sq : d5^2=5 := Real.sq_sqrt (by norm_num)
theorem d5_gt_one : 1<d5 := by
  have hp : 0≤d5 := Real.sqrt_nonneg _
  by_contra! h
  nlinarith [d5_sq, mul_nonneg hp (sub_nonneg.mpr h)]

theorem d5_pos : 0<d5 := by linarith [d5_gt_one]

theorem ev_gt_one : 1<ev := by unfold ev; linarith [d5_gt_one]

theorem ev_inv : ev⁻¹=(3-d5)/2 := by
  apply inv_eq_of_mul_eq_one_right
  unfold ev
  nlinarith [d5_sq]

theorem ev_trace : ev+ev⁻¹=3 := by rw [ev_inv]; unfold ev; ring

theorem bb₀_pos : 0<bb₀ := by
  unfold bb₀
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr d5_gt_one)) (by positivity [d5_pos])

theorem bb₁_pos : 0<bb₁ := by unfold bb₁; positivity [d5_pos]

theorem bb₂_pos : 0<bb₂ := by unfold bb₂; positivity [d5_pos]

theorem bb_corner : bb₀*bb₂=9/5 := by
  unfold bb₀ bb₂
  field_simp [d5_pos.ne']
  nlinarith [d5_sq]

theorem bb_offdiag : bb₁*bb₁=4/5 := by
  unfold bb₁
  field_simp [d5_pos.ne']
  nlinarith [d5_sq]

theorem bb_det_real : bb₀*bb₂ - bb₁*bb₁=1 := by rw [bb_corner,bb_offdiag]; norm_num

theorem bb_det : (bb₀:ℂ)*(bb₂:ℂ) - (bb₁:ℂ)*(bb₁:ℂ)=1 := by exact_mod_cast bb_det_real

theorem ev_ne : (ev:ℂ) ≠ 0 := by exact_mod_cast (show ev≠0 by linarith [ev_gt_one])

theorem ev_ne_inv : (ev:ℂ)≠(ev:ℂ)⁻¹ := by
  have h₀ : 0<ev := by linarith [ev_gt_one]
  have h₁ : ev⁻¹<1 := (inv_lt_one₀ h₀).2 ev_gt_one
  exact_mod_cast (show ev≠ev⁻¹ by linarith [ev_gt_one])

def explicitA : SLC := diag (ev:ℂ) ev_ne
def explicitB : SLC := initialB (bb₀:ℂ) (bb₁:ℂ) (bb₁:ℂ) (bb₂:ℂ) bb_det

theorem explicit_traceA : trace explicitA.val=3 := by
  have h := congrArg (fun t : ℝ => (t:ℂ)) ev_trace
  simpa [explicitA,diag,Matrix.trace_fin_two_of,Complex.ofReal_inv] using h

theorem explicit_traceB : trace explicitB.val=3 := by
  have h : bb₀+bb₂=3 := by unfold bb₀ bb₂; field_simp [d5_pos.ne']; ring
  have h' := congrArg (fun t : ℝ => (t:ℂ)) h
  simpa [explicitB,initialB,Matrix.trace_fin_two_of] using h'

theorem explicit_traceAB : trace (explicitA*explicitB).val=3 := by
  have h : ev*bb₀+ev⁻¹*bb₂=3 := by
    rw [ev_inv]
    unfold ev bb₀ bb₂
    field_simp [d5_pos.ne']
    ring
  have h' := congrArg (fun t : ℝ => (t:ℂ)) h
  simpa [explicitA,explicitB,diag,initialB,Matrix.trace_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two,Complex.ofReal_inv] using h'

theorem comm_trace_formula (a p q r s : ℂ) (ha : a≠0) (hd : p*s-q*r=1) :
    trace (comm (diag a ha) (initialB p q r s hd)).val=2-q*r*(a-a⁻¹)^2 := by
  simp [comm,diag,initialB, Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  field_simp [ha]
  linear_combination 2*a^2*hd

theorem comm_upperRight_formula (a p q r s : ℂ) (ha : a≠0) (hd : p*s-q*r=1) :
    (comm (diag a ha) (initialB p q r s hd)).val 0 1 = p*q*(a^2-1) := by
  simp [comm,diag,initialB, Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  field_simp [ha]
  ring

theorem explicit_comm_trace : trace (comm explicitA explicitB).val=-2 := by
  unfold explicitA explicitB
  rw [comm_trace_formula]
  have hq : (bb₁:ℂ)*(bb₁:ℂ)=4/5 := calc
    _ = ((bb₁*bb₁:ℝ):ℂ) := by push_cast; rfl
    _ = ((4/5:ℝ):ℂ) := congrArg (fun t : ℝ => (t:ℂ)) bb_offdiag
    _ = _ := by norm_num
  have he : ev-ev⁻¹=d5 := by rw [ev_inv]; unfold ev; ring
  have hE : (ev:ℂ)-(ev:ℂ)⁻¹=(d5:ℂ) := by exact_mod_cast he
  have hs : (d5:ℂ)^2=5 := by exact_mod_cast d5_sq
  rw [hq,hE,hs]
  norm_num

theorem explicit_comm_noncentral_entry : (comm explicitA explicitB).val 0 1 ≠ 0 := by
  unfold explicitA explicitB
  rw [comm_upperRight_formula]
  have hp : (bb₀:ℂ)≠0 := by exact_mod_cast bb₀_pos.ne'
  have hq : (bb₁:ℂ)≠0 := by exact_mod_cast bb₁_pos.ne'
  have ha : (ev:ℂ)^2-1≠0 := by
    exact_mod_cast (show ev^2-1≠0 from ne_of_gt (by nlinarith [ev_gt_one]))
  exact mul_ne_zero (mul_ne_zero hp hq) ha

theorem explicit_chart : explicitA.val ∈ matrixChart := by
  refine ⟨by rw [explicitA.property]; norm_num, ?_⟩
  change 4 < (traceSq explicitA.val).re
  rw [traceSq,explicitA.property,div_one,explicit_traceA]
  norm_num

end
end FGLength
