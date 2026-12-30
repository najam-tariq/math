import NT.GeometryAndTopology.LengthContinuation.FramedModuli

namespace FGLength

open Matrix Complex
open scoped MatrixGroups

noncomputable section

/-- The literal comparison of two projective framed matrix systems:
insert any invertible change-of-basis matrix and independent nonzero
representative scalars for the two projective matrices and line. -/
def GLFrameChange (r s : RawFrame) : Prop :=
  ∃ (g h : M2) (a b c : ℂ), g*h=1 ∧ h*g=1 ∧ a≠0 ∧ b≠0 ∧ c≠0 ∧
    s.a.val = a • (g*r.a.val*h) ∧ s.b.val = b • (g*r.b.val*h) ∧
    s.v = c • (g *ᵥ r.v)

theorem scalar_action (c : ℂ) (M : M2) :
    Matrix.scalar (Fin 2) c * M = c • M := by
  ext i j
  simp [Matrix.scalar,Matrix.diagonal_mul]

theorem one_center_scalar (d : SLC) (hd : project d = 1) :
    ∃ c : ℂ, c≠0 ∧ Matrix.scalar (Fin 2) c = d.val := by
  obtain ⟨c,hc,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff _).mp hd : d ∈ Subgroup.center SLC)
  refine ⟨c,?_ ,he⟩
  intro h
  simp [h] at hc

theorem normalize_invertible (g : M2) (h : det g ≠ 0) :
    ∃ (k : ℂ) (G : SLC), k ≠ 0 ∧ G.val = k • g := by
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (det g)⁻¹ (show 0 < (2:ℕ) by decide)
  have hne : k≠0 := by
    intro he
    simp [he] at hk
    exact h hk.symm
  let G : SLC := ⟨k • g,by rw [Matrix.det_smul,Fintype.card_fin,hk,inv_mul_cancel₀ h]⟩
  exact ⟨k,G,hne,rfl⟩

theorem GLFrameChange_of_change {r s : RawFrame} (h : FrameChange r s) :
    GLFrameChange r s := by
  obtain ⟨G,d,e,c,hd,he,hc,ha,hb,hv⟩ := h
  obtain ⟨a,ha0,hda⟩ := one_center_scalar d hd
  obtain ⟨b,hb0,heb⟩ := one_center_scalar e he
  refine ⟨G.val,(G⁻¹).val,a,b,c,congrArg Subtype.val (mul_inv_cancel G),
    congrArg Subtype.val (inv_mul_cancel G),ha0,hb0,hc,?_ ,?_ ,hv⟩
  · rw [ha]
    change d.val * (G.val*r.a.val*(G⁻¹).val) = _
    rw [← hda,scalar_action]
  · rw [hb]
    change e.val * (G.val*r.b.val*(G⁻¹).val) = _
    rw [← heb,scalar_action]

theorem projective_comparison_exact {r s : RawFrame} :
    FrameChange r s ↔ GLFrameChange r s := by
  refine ⟨GLFrameChange_of_change,?_⟩
  rintro ⟨g,h,a,b,c,hgh,hhg,ha0,hb0,hc0,ha,hb,hv⟩
  have hdet : det g ≠ 0 := by
    have hh := congrArg det hgh
    rw [Matrix.det_mul,Matrix.det_one] at hh
    intro hz
    simp [hz] at hh
  obtain ⟨k,G,hk,hG⟩ := normalize_invertible g hdet
  have hGi : (G⁻¹).val = k⁻¹ • h := by
    have hh : G.val * (k⁻¹ • h) = 1 := by
      rw [hG,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hk,
        one_smul,hgh]
    calc
      (G⁻¹).val = (G⁻¹).val * 1 := (Matrix.mul_one _).symm
      _ = ((G⁻¹).val * G.val) * (k⁻¹ • h) := by rw [Matrix.mul_assoc,hh]
      _ = _ := by
        have h' : (G⁻¹).val * G.val = (1:M2) := congrArg Subtype.val (inv_mul_cancel G)
        rw [h',Matrix.one_mul]
  have hCg (x : SLC) : (cConj G x).val = g*x.val*h := by
    change G.val*x.val*(G⁻¹).val = _
    rw [hG,hGi,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      smul_smul,inv_mul_cancel₀ hk,one_smul]
  have ha' : s.a.val = a • (cConj G r.a).val := by rwa [hCg]
  have hb' : s.b.val = b • (cConj G r.b).val := by rwa [hCg]
  have twoRoot (x y : SLC) (c : ℂ) (he : x.val = c • y.val) : c^2=1 := by
    have h := congrArg det he
    rw [x.property,Matrix.det_smul,Fintype.card_fin,y.property,mul_one] at h
    exact h.symm
  let Da : SLC := ⟨Matrix.scalar (Fin 2) a,by
    change det (Matrix.diagonal (fun _ : Fin 2 => a)) = 1
    simpa [Matrix.det_diagonal] using twoRoot _ _ _ ha'⟩
  let Db : SLC := ⟨Matrix.scalar (Fin 2) b,by
    change det (Matrix.diagonal (fun _ : Fin 2 => b)) = 1
    simpa [Matrix.det_diagonal] using twoRoot _ _ _ hb'⟩
  have hDa : project Da = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨a,by simpa using twoRoot _ _ _ ha',rfl⟩)
  have hDb : project Db = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨b,by simpa using twoRoot _ _ _ hb',rfl⟩)
  refine ⟨G,Da,Db,c/k,hDa,hDb,div_ne_zero hc0 hk,?_ ,?_ ,?_⟩
  · apply Subtype.ext
    change s.a.val = Matrix.scalar (Fin 2) a * _
    rw [scalar_action]
    exact ha'
  · apply Subtype.ext
    change s.b.val = Matrix.scalar (Fin 2) b * _
    rw [scalar_action]
    exact hb'
  · rw [hv,hG,Matrix.smul_mulVec,smul_smul,div_mul_cancel₀ _ hk]

#print axioms projective_comparison_exact

end
end FGLength
