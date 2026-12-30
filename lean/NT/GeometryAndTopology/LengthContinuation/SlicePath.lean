import NT.GeometryAndTopology.LengthContinuation.FrameSlice
import NT.GeometryAndTopology.LengthContinuation.ProjectiveFrames

namespace FGLength
open Matrix Set Topology Filter
open scoped MatrixGroups Matrix.Norms.Elementwise

noncomputable section

theorem ratioDiagonal_inv {s : ℂ} (hs : s ≠ 0) :
    ratioDiagonal s * ratioDiagonal s⁻¹ = 1 ∧ ratioDiagonal s⁻¹ * ratioDiagonal s = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [ratioDiagonal,hs]

theorem normalized_conjugation {s k : ℂ} (hs : s ≠ 0) (hk : k ≠ 0)
    (G : SLC) (hG : G.val = k • ratioDiagonal s) (X : SLC) :
    (cConj G X).val = ratioDiagonal s * X.val * ratioDiagonal s⁻¹ := by
  have hGi : (G⁻¹).val = k⁻¹ • ratioDiagonal s⁻¹ := by
    have h : G.val*(k⁻¹ • ratioDiagonal s⁻¹) = 1 := by
      rw [hG,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hk,one_smul,(ratioDiagonal_inv hs).1]
    calc
      (G⁻¹).val = (G⁻¹).val * 1 := (Matrix.mul_one _).symm
      _ = ((G⁻¹).val * G.val) * (k⁻¹ • ratioDiagonal s⁻¹) := by rw [Matrix.mul_assoc,h]
      _ = _ := by
        have hi : (G⁻¹).val * G.val = (1:M2) := congrArg Subtype.val (inv_mul_cancel G)
        rw [hi,Matrix.one_mul]
  change G.val*X.val*(G⁻¹).val = _
  rw [hG,hGi,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,inv_mul_cancel₀ hk,one_smul]

theorem scaledComm_scaled (X Y : SLC) (a b : ℂ) :
    scaledComm (a • X.val) (b • Y.val) = (a^2*b^2) • (comm X Y).val := by
  unfold scaledComm
  rw [Matrix.adjugate_smul,Matrix.adjugate_smul,Fintype.card_fin]
  norm_num
  simp only [smul_smul]
  change (b * (a * (b * a))) • (X.val * Y.val * X.val.adjugate * Y.val.adjugate) =
    (a^2*b^2) • (X.val * Y.val * X.val.adjugate * Y.val.adjugate)
  congr 1
  ring

theorem frameComm_conj (G A B : SLC) :
    comm (cConj G A) (cConj G B) = cConj G (comm A B) := by
  unfold cConj comm
  group

theorem affineFrame_vector {a c d z : ℂ} (h : affineFrame a c d z) :
    ∃ m : ℂ, scaledComm (ratioDiagonal a) (normalizedB c d) *ᵥ (![z,1] : Vec) =
      m • (![z,1] : Vec) := by
  let Cv : Vec := scaledComm (ratioDiagonal a) (normalizedB c d) *ᵥ (![z,1] : Vec)
  refine ⟨Cv 1,?_⟩
  change Cv = Cv 1 • (![z,1] : Vec)
  funext i
  fin_cases i
  · exact h
  · simp

/-- The normalized full framed coordinates describe the same marked
matrices and peripheral line as the entire original path. -/
theorem normalized_frame_path (u : UnitInterval) :
    let t := pathT bb₀ bb₂ u.val
    ∃ (G : SLC) (e : ℂ), e ≠ 0 ∧
      ratioDiagonal witnessRatio = (ev:ℂ) • (cConj G explicitA).val ∧
      normalizedB (witnessC t) (witnessD t) =
        ((bb₀:ℂ)*t)⁻¹ • (cConj G (Bpath u)).val ∧
      (![witnessZ t,1] : Vec) = e • (G.val *ᵥ fixedPeripheralVector) := by
  let t := pathT bb₀ bb₂ u.val
  have ht : t ≠ 0 := pathT_ne bb₀_pos bb₂_pos u.property
  have hp : (bb₀:ℂ) ≠ 0 := by exact_mod_cast bb₀_pos.ne'
  have hb : (bb₁:ℂ) ≠ 0 := by exact_mod_cast bb₁_pos.ne'
  let g := ((bb₀:ℂ)*t)/((bb₁:ℂ)*t⁻¹)
  have hg : g ≠ 0 := div_ne_zero (mul_ne_zero hp ht) (mul_ne_zero hb (inv_ne_zero ht))
  have hdet : (ratioDiagonal g).det ≠ 0 := by simpa [ratioDiagonal,det_fin_two_of] using hg
  obtain ⟨k,G,hk,hG⟩ := normalize_invertible (ratioDiagonal g) hdet
  have hA : ratioDiagonal witnessRatio = (ev:ℂ) • (cConj G explicitA).val := by
    rw [normalized_conjugation hg hk G hG]
    exact (raw_diagonal_normalizes _ _ ev_ne hg).symm
  have hB : normalizedB (witnessC t) (witnessD t) =
      ((bb₀:ℂ)*t)⁻¹ • (cConj G (Bpath u)).val := by
    rw [normalized_conjugation hg hk G hG, Bpath_coords]
    exact (raw_B_normalizes _ _ _ _ (mul_ne_zero hp ht) (mul_ne_zero hb (inv_ne_zero ht))).symm
  let v : Vec := ![witnessZ t,1]
  have hv : v ≠ 0 := by
    intro h
    have hv' : (1:ℂ) = 0 := congrFun h 1
    norm_num at hv'
  obtain ⟨m,hm⟩ := affineFrame_vector (normalized_witness_in_slice ht).2.2
  let C := comm (cConj G explicitA) (cConj G (Bpath u))
  let s : ℂ := (ev:ℂ)^2 * (((bb₀:ℂ)*t)⁻¹)^2
  have hs : s ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ev_ne) (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hp ht)))
  have hm' : (s • C.val) *ᵥ v = m • v := by
    simpa only [hA,hB,scaledComm_scaled] using hm
  rw [Matrix.smul_mulVec] at hm'
  have hCv : C.val *ᵥ v = (s⁻¹*m) • v := by
    simpa [smul_smul,hs] using congrArg (fun w : Vec => s⁻¹ • w) hm'
  let w : Vec := (G⁻¹).val *ᵥ v
  have hi : G.val * (G⁻¹).val = (1 : M2) := congrArg Subtype.val (mul_inv_cancel G)
  have hGw : G.val *ᵥ w = v := by
    rw [show w = (G⁻¹).val *ᵥ v from rfl, Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro h
    rw [h,Matrix.mulVec_zero] at hGw
    exact hv hGw.symm
  have hc : (comm explicitA (Bpath u)).val * (G⁻¹).val = (G⁻¹).val * C.val := by
    have h : comm explicitA (Bpath u) * G⁻¹ = G⁻¹ * C := by
      unfold C
      rw [frameComm_conj]
      unfold cConj
      group
    exact congrArg (fun x : SLC => x.val) h
  have hwc : (comm explicitA (Bpath u)).val *ᵥ w = (s⁻¹*m) • w := by
    change (comm explicitA (Bpath u)).val *ᵥ ((G⁻¹).val *ᵥ v) =
      (s⁻¹*m) • ((G⁻¹).val *ᵥ v)
    rw [Matrix.mulVec_mulVec,hc,← Matrix.mulVec_mulVec,hCv,Matrix.mulVec_smul]
  obtain ⟨e,he⟩ := (Bpath_fixed_frame.2 u).2 w _ hwc
  have he0 : e ≠ 0 := fun h => hw (by rw [he,h,zero_smul])
  refine ⟨G,e,he0,hA,hB,?_⟩
  change v = e • (G.val *ᵥ fixedPeripheralVector)
  rw [← hGw,he,Matrix.mulVec_smul]

#print axioms normalized_frame_path

end
end FGLength
