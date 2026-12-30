import NT.GeometryAndTopology.LengthContinuation.FramedModuli

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups Matrix.Norms.Elementwise

noncomputable section

def ratioDiagonal (a : ℂ) : M2 := !![a,0;0,1]

def normalizedB (c d : ℂ) : M2 := !![1,1;c,d]

/-- The commutator of projective representatives, multiplied by their
two determinants. This eliminates any denominators from framing. -/
def scaledComm (A B : M2) : M2 := A*B*A.adjugate*B.adjugate

def affineFrame (a c d z : ℂ) : Prop :=
  let v : Vec := ![z,1]
  let Cv := scaledComm (ratioDiagonal a) (normalizedB c d) *ᵥ v
  Cv 0 = Cv 1 * z

def fourthCoordinate (a c z : ℂ) : ℂ := (c*(a+1)*z-a)/(c*z^2)

theorem framing_equation {a c d z : ℂ} (ha : a ≠ 1) :
    affineFrame a c d z ↔ a-c*(a+1)*z+c*d*z^2 = 0 := by
  have h :
      let v : Vec := ![z,1]
      let Cv := scaledComm (ratioDiagonal a) (normalizedB c d) *ᵥ v
      Cv 0 - Cv 1*z = (a-1)*(a-c*(a+1)*z+c*d*z^2) := by
    simp [scaledComm,ratioDiagonal,normalizedB,Matrix.adjugate_fin_two,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  unfold affineFrame
  rw [← sub_eq_zero,h,mul_eq_zero]
  simp [sub_ne_zero.mpr ha]

theorem affineFrame_iff_fourth {a c d z : ℂ} (ha : a ≠ 1) (hc : c ≠ 0) (hz : z ≠ 0) :
    affineFrame a c d z ↔ d = fourthCoordinate a c z := by
  rw [framing_equation ha]
  unfold fourthCoordinate
  rw [eq_div_iff (mul_ne_zero hc (pow_ne_zero _ hz))]
  constructor <;> intro he
  · linear_combination he
  · linear_combination he

theorem raw_diagonal_normalizes (l g : ℂ) (hl : l ≠ 0) (hg : g ≠ 0) :
    l • (ratioDiagonal g * (diag l hl).val * ratioDiagonal g⁻¹) = ratioDiagonal (l^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ratioDiagonal,diag,Matrix.smul_apply] <;> field_simp [hl,hg]

theorem raw_B_normalizes (p q r s : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    p⁻¹ • (ratioDiagonal (p/q) * (!![p,q;r,s] : M2) * ratioDiagonal (p/q)⁻¹) =
      normalizedB (q*r/p^2) (s/p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ratioDiagonal,normalizedB,Matrix.smul_apply] <;> field_simp [hp,hq]

def witnessRatio : ℂ := (ev:ℂ)^2
def witnessC (t : ℂ) : ℂ := ((bb₁:ℂ)*t⁻¹)*((bb₁:ℂ)*t)/((bb₀:ℂ)*t)^2
def witnessD (t : ℂ) : ℂ := ((bb₂:ℂ)*t⁻¹)/((bb₀:ℂ)*t)
def witnessZ (t : ℂ) : ℂ := (witnessRatio+1)/(2*witnessD t)

theorem ratio_ne_one : witnessRatio ≠ 1 := by
  have h : (ev^2 : ℝ) > 1 := by nlinarith [ev_gt_one]
  unfold witnessRatio
  exact_mod_cast h.ne'

theorem ratio_ne_zero : witnessRatio ≠ 0 := pow_ne_zero _ ev_ne

theorem ratio_sum_square : (witnessRatio+1)^2 = 9 * witnessRatio := by
  have h : (ev:ℂ)+(ev:ℂ)⁻¹ = 3 := by exact_mod_cast ev_trace
  have h' := congrArg (fun x : ℂ => x*(ev:ℂ)) h
  dsimp only at h'
  rw [add_mul,inv_mul_cancel₀ ev_ne] at h'
  unfold witnessRatio
  rw [pow_two (a := (ev:ℂ)),h']
  ring

theorem normalized_products {t : ℂ} (ht : t ≠ 0) :
    witnessD t ≠ 0 ∧ witnessC t ≠ 0 ∧
    witnessD t-witnessC t = ((bb₀:ℂ)*t)⁻¹^2 ∧
    witnessC t*(witnessRatio+1)^2 = 4*witnessRatio*witnessD t := by
  have hp : (bb₀:ℂ) ≠ 0 := by exact_mod_cast bb₀_pos.ne'
  have hq : (bb₁:ℂ) ≠ 0 := by exact_mod_cast bb₁_pos.ne'
  have hs : (bb₂:ℂ) ≠ 0 := by exact_mod_cast bb₂_pos.ne'
  refine ⟨?_,?_,?_,?_⟩
  · unfold witnessD; exact div_ne_zero (mul_ne_zero hs (inv_ne_zero ht)) (mul_ne_zero hp ht)
  · unfold witnessC
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hq (inv_ne_zero ht)) (mul_ne_zero hq ht))
      (pow_ne_zero _ (mul_ne_zero hp ht))
  · unfold witnessD witnessC
    field_simp [hp,ht]
    linear_combination bb_det
  · rw [ratio_sum_square]
    unfold witnessC witnessD
    have he₁ := congrArg (fun x : ℝ => (x:ℂ)) bb_corner
    have he₂ := congrArg (fun x : ℝ => (x:ℂ)) bb_offdiag
    push_cast at he₁ he₂
    field_simp [hp,ht]
    linear_combination 9*witnessRatio*he₂ - 4*witnessRatio*he₁

theorem normalized_witness_in_slice {t : ℂ} (ht : t ≠ 0) :
    witnessZ t ≠ 0 ∧ (normalizedB (witnessC t) (witnessD t)).det ≠ 0 ∧
    affineFrame witnessRatio (witnessC t) (witnessD t) (witnessZ t) := by
  obtain ⟨hd,hc,he,hs⟩ := normalized_products ht
  have hl : witnessRatio+1 ≠ 0 := fun h => by
    have hsq := ratio_sum_square
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hsq
    exact mul_ne_zero (by norm_num : (9:ℂ) ≠ 0) ratio_ne_zero hsq.symm
  refine ⟨div_ne_zero hl (mul_ne_zero (by norm_num) hd),?_,?_⟩
  · simp only [normalizedB,Matrix.det_fin_two_of,one_mul]
    rw [he]
    have hp : (bb₀:ℂ) ≠ 0 := by exact_mod_cast bb₀_pos.ne'
    exact pow_ne_zero _ (inv_ne_zero (mul_ne_zero hp ht))
  · rw [framing_equation ratio_ne_one]
    unfold witnessZ
    field_simp [hd]
    linear_combination -hs

/-- The slice depends holomorphically on its three coordinates and is
open in all of them, not just on the type-preserving locus. -/
def sliceDomain : Set (ℂ × ℂ × ℂ) :=
  {x | x.1 ≠ 0 ∧ x.1 ≠ 1 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
    fourthCoordinate x.1 x.2.1 x.2.2 ≠ x.2.1 ∧
    traceSq (ratioDiagonal x.1) ∈ rightHalf}

theorem normalized_trace (a : ℂ) :
    traceSq (ratioDiagonal a) = (a+1)^2/a := by simp [ratioDiagonal,traceSq,Matrix.trace_fin_two_of,
      Matrix.det_fin_two_of]

theorem normalized_path_point (u : UnitInterval) :
    let t := pathT bb₀ bb₂ u.val
    (witnessRatio,witnessC t,witnessZ t) ∈ sliceDomain := by
  let t := pathT bb₀ bb₂ u.val
  have ht : t ≠ 0 := pathT_ne bb₀_pos bb₂_pos u.property
  obtain ⟨hd,hc,he,_⟩ := normalized_products ht
  obtain ⟨hz,_,hf⟩ := normalized_witness_in_slice ht
  have hd' : witnessD t = fourthCoordinate witnessRatio (witnessC t) (witnessZ t) :=
    (affineFrame_iff_fourth ratio_ne_one hc hz).1 hf
  refine ⟨ratio_ne_zero,ratio_ne_one,hc,hz,?_,?_⟩
  · change fourthCoordinate witnessRatio (witnessC t) (witnessZ t) ≠ witnessC t
    rw [← hd',← sub_ne_zero,he]
    have hp : (bb₀:ℂ) ≠ 0 := by exact_mod_cast bb₀_pos.ne'
    exact pow_ne_zero _ (inv_ne_zero (mul_ne_zero hp ht))
  · change 4 < (traceSq (ratioDiagonal witnessRatio)).re
    have H : traceSq (ratioDiagonal witnessRatio) = 9 := by
      rw [normalized_trace,ratio_sum_square]
      exact mul_div_cancel_right₀ _ ratio_ne_zero
    rw [H]
    norm_num

theorem slice_holomorphic (x : ℂ × ℂ × ℂ) (h : x ∈ sliceDomain) :
    AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => matrixLength (ratioDiagonal z.1)) x := by
  have hd : (ratioDiagonal x.1).det ≠ 0 := by simpa [ratioDiagonal,det_fin_two_of] using h.1
  have ha : AnalyticAt ℂ (fun y : ℂ => (y+1)^2/y) x.1 :=
    ((analyticAt_id.add analyticAt_const).pow 2).div analyticAt_id h.1
  have hf : AnalyticAt ℂ (fun y : ℂ => lengthOnHalfPlane ((y+1)^2/y)) x.1 :=
    (analytic_scalar _ ((normalized_trace x.1) ▸ h.2.2.2.2.2)).comp ha
  simpa only [matrixLength,normalized_trace,Function.comp_def] using
    (hf.comp (analyticAt_fst (𝕜 := ℂ) (p := x)))

#print axioms affineFrame_iff_fourth
#print axioms normalized_witness_in_slice
#print axioms slice_holomorphic

end
end FGLength
