import Witness.LanfordWienerVariation

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section

/-- A norm bound at the reference point and a separate
bound on the change in the quantity being estimated. -/
structure LanfordVariation {E : Type*} [SeminormedAddCommGroup E]
    (x x₀ : E) (C D : ℝ) : Prop where
  cn : ‖x₀‖≤C
  dn : ‖x-x₀‖≤D

namespace LanfordVariation

variable {E : Type*} [SeminormedAddCommGroup E]
variable {x x₀ y y₀ : E} {C D B F : ℝ}

theorem c_nonneg (h : LanfordVariation x x₀ C D) : 0≤C := (norm_nonneg _).trans h.cn
theorem d_nonneg (h : LanfordVariation x x₀ C D) : 0≤D := (norm_nonneg _).trans h.dn

theorem actual_norm (h : LanfordVariation x x₀ C D) : ‖x‖≤C+D := by
  have hh := norm_add_le (x-x₀) x₀
  rw [sub_add_cancel] at hh
  linarith only [hh,h.cn,h.dn]

theorem enlarge (h : LanfordVariation x x₀ C D) {C' D' : ℝ} (hC : C≤C') (hD : D≤D') :
    LanfordVariation x x₀ C' D' :=
  ⟨h.cn.trans hC,h.dn.trans hD⟩

theorem constant (x : E) (h : ‖x‖≤C) : LanfordVariation x x C 0 :=
  ⟨h,by simp⟩

theorem add (h : LanfordVariation x x₀ C D) (k : LanfordVariation y y₀ B F) :
    LanfordVariation (x+y) (x₀+y₀) (C+B) (D+F) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.cn k.cn),?_⟩
  rw [show x+y-(x₀+y₀)=(x-x₀)+(y-y₀) by abel]
  exact (norm_add_le _ _).trans (add_le_add h.dn k.dn)

theorem neg (h : LanfordVariation x x₀ C D) :
    LanfordVariation (-x) (-x₀) C D := by
  refine ⟨by simpa only [norm_neg] using h.cn,?_⟩
  rw [show -x-(-x₀)= -(x-x₀) by abel,norm_neg]
  exact h.dn

theorem sub (h : LanfordVariation x x₀ C D) (k : LanfordVariation y y₀ B F) :
    LanfordVariation (x-y) (x₀-y₀) (C+B) (D+F) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private theorem norm_add_three (x y z : E) : ‖x+y+z‖≤‖x‖+‖y‖+‖z‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem smul [NormedSpace ℝ E] {a a₀ : ℝ} (r : LanfordVariation a a₀ C D)
    (u : LanfordVariation x x₀ B F) :
    LanfordVariation (a • x) (a₀ • x₀) (C*B) (C*F+D*B+D*F) := by
  refine ⟨?_,?_⟩
  · rw [norm_smul]
    exact mul_le_mul r.cn u.cn (norm_nonneg _) r.c_nonneg
  · have he : a • x-a₀ • x₀ =
        a₀ • (x-x₀)+(a-a₀) • x₀+(a-a₀) • (x-x₀) := by
      simp only [sub_smul,smul_sub]
      abel
    rw [he]
    refine (norm_add_three _ _ _).trans ?_
    simp only [norm_smul]
    exact add_le_add (add_le_add
      (mul_le_mul r.cn u.dn (norm_nonneg _) r.c_nonneg)
      (mul_le_mul r.dn u.cn (norm_nonneg _) r.d_nonneg))
      (mul_le_mul r.dn u.dn (norm_nonneg _) r.d_nonneg)

theorem scalar_mul {a a₀ b b₀ : ℝ} (h : LanfordVariation a a₀ C D)
    (k : LanfordVariation b b₀ B F) :
    LanfordVariation (a*b) (a₀*b₀) (C*B) (C*F+D*B+D*F) := h.smul k

theorem inverse {a a₀ m : ℝ} (h : LanfordVariation a a₀ C D)
    (hm : 0 < m) (ha : m ≤ a) (h₀ : m ≤ a₀) :
    LanfordVariation a⁻¹ a₀⁻¹ (1/m) (D/(m*m)) := by
  have ha' := hm.trans_le ha
  have h₀' := hm.trans_le h₀
  constructor
  · rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₀'),inv_eq_one_div]
    exact one_div_le_one_div_of_le hm h₀
  · have he : a⁻¹-a₀⁻¹= -(a-a₀)/(a*a₀) := by
      field_simp [ha'.ne',h₀'.ne']; ring
    rw [he,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (mul_pos ha' h₀')]
    have hh : m*m ≤ a*a₀ := mul_le_mul ha h₀ hm.le ha'.le
    have hD : |a-a₀|≤D := by simpa only [Real.norm_eq_abs] using h.dn
    exact div_le_div_of_nonneg_right hD (mul_nonneg ha'.le h₀'.le) |>.trans
      (div_le_div_of_nonneg_left h.d_nonneg (mul_pos hm hm) hh)

theorem cauchy_mul {f f₀ g g₀ : WienerCoeffs} (h : LanfordVariation f f₀ C D)
    (k : LanfordVariation g g₀ B F) :
    LanfordVariation (wienerMul f g) (wienerMul f₀ g₀) (C*B) (C*F+D*B+D*F) := by
  refine ⟨(wienerMul_norm_le _ _).trans (mul_le_mul h.cn k.cn (norm_nonneg _) h.c_nonneg),?_⟩
  have he : wienerMul f g-wienerMul f₀ g₀ =
      wienerMul f₀ (g-g₀)+wienerMul (f-f₀) g₀+wienerMul (f-f₀) (g-g₀) := by
    simp only [wienerMul_sub_left,wienerMul_sub_right]
    abel
  rw [he]
  refine (norm_add_three _ _ _).trans ?_
  exact add_le_add (add_le_add
    ((wienerMul_norm_le _ _).trans (mul_le_mul h.cn k.dn (norm_nonneg _) h.c_nonneg))
    ((wienerMul_norm_le _ _).trans (mul_le_mul h.dn k.cn (norm_nonneg _) h.d_nonneg)))
    ((wienerMul_norm_le _ _).trans (mul_le_mul h.dn k.dn (norm_nonneg _) h.d_nonneg))

end LanfordVariation

#print axioms LanfordVariation.smul
#print axioms LanfordVariation.inverse
#print axioms LanfordVariation.cauchy_mul

end
end FeigenbaumTangency
