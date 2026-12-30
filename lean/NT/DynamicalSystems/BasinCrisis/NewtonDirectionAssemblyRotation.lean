import NT.DynamicalSystems.BasinCrisis.NewtonReducedRowVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem complex_scaled_difference {a b x y : ℂ} {K D W E : ℝ}
    (hx : ‖x‖ ≤ K) (hxy : ‖x-y‖ ≤ D) (hb : ‖b‖ ≤ W) (hab : ‖a-b‖ ≤ E) :
    ‖a*x-b*y‖ ≤ K*E+D*W := by
  rw [show a*x-b*y = (a-b)*x+b*(x-y) by ring]
  have h₁ : ‖(a-b)*x‖ ≤ E*K := (norm_mul_le _ _).trans
    (mul_le_mul hab hx (norm_nonneg _) ((norm_nonneg _).trans hab))
  have h₂ : ‖b*(x-y)‖ ≤ W*D := (norm_mul_le _ _).trans
    (mul_le_mul hb hxy (norm_nonneg _) ((norm_nonneg _).trans hb))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

private theorem complex_affine_difference {a b x y u v : ℂ} {K D W E A : ℝ}
    (hx : ‖x‖ ≤ K) (hxy : ‖x-y‖ ≤ D) (hb : ‖b‖ ≤ W) (hab : ‖a-b‖ ≤ E)
    (huv : ‖u-v‖ ≤ A) :
    ‖u+a*x-(v+b*y)‖ ≤ A+K*E+D*W := by
  rw [show u+a*x-(v+b*y) = (u-v)+(a*x-b*y) by ring]
  exact ((norm_add_le _ _).trans (add_le_add huv (complex_scaled_difference hx hxy hb hab))).trans_eq (by ring)

theorem newton_direction_affine_combination_rotation {s K D W E A : ℝ}
    (p q u v : NewtonDirections (NewtonAnalytic s)) (a b : ℂ)
    (hu : newtonDirectionSize u ≤ K) (hd : newtonDirectionSize (u-v) ≤ D)
    (hb : ‖b‖ ≤ W) (he : ‖a-b‖ ≤ E) (hp : newtonDirectionSize (p-q) ≤ A) :
    newtonDirectionSize (p+a • u-(q+b • v)) ≤ A+K*E+D*W := by
  obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅⟩ := (newtonDirectionSize_le u K).1 hu
  obtain ⟨hd₁,hd₂,hd₃,hd₄,hd₅⟩ := (newtonDirectionSize_le (u-v) D).1 hd
  obtain ⟨hp₁,hp₂,hp₃,hp₄,hp₅⟩ := (newtonDirectionSize_le (p-q) A).1 hp
  exact (newtonDirectionSize_le _ _).2
    ⟨newton_affine_row_sum_difference hu₁ hd₁ hb he hp₁,
      newton_affine_row_sum_difference hu₂ hd₂ hb he hp₂,
      newton_affine_row_sum_difference hu₃ hd₃ hb he hp₃,
      complex_affine_difference hu₄ hd₄ hb he hp₄,
      complex_affine_difference hu₅ hd₅ hb he hp₅⟩

/-- Assemble the actual particular and free top directions from the
compared slow rows, tangent scalars, and normalized cohomology solves. -/
theorem newton_top_directions_rotation {s K D W₀ Wq E₀ Eq A₀ Aq : ℝ}
    (S T : NewtonSlowReduction (NewtonAnalytic s)) (U V : NewtonTangentReduction (NewtonAnalytic s))
    (y0 yv z0 zv t0 tq u0 uq : NewtonAnalytic s)
    (hKv : ‖S.fastv.val‖ ≤ K) (hKy : ‖yv.val‖ ≤ K) (hKm : ‖S.mv‖ ≤ K)
    (hDv : ‖(S.fastv-T.fastv).val‖ ≤ D) (hDy : ‖(yv-zv).val‖ ≤ D) (hDm : ‖S.mv-T.mv‖ ≤ D)
    (hW₀ : ‖V.v0‖ ≤ W₀) (hWq : ‖V.vq‖ ≤ Wq)
    (hE₀ : ‖U.v0-V.v0‖ ≤ E₀) (hEq : ‖U.vq-V.vq‖ ≤ Eq)
    (hA₀ : 0 ≤ A₀) (hAq : 0 ≤ Aq) (hK : 1 ≤ K)
    (hf : ‖(S.fast0-T.fast0).val‖ ≤ A₀) (hy : ‖(y0-z0).val‖ ≤ A₀) (hm : ‖S.m0-T.m0‖ ≤ A₀)
    (ht₀ : ‖(t0-u0).val‖ ≤ A₀) (htq : ‖(tq-uq).val‖ ≤ Aq) :
    newtonDirectionSize (direction0 S U y0 yv t0-direction0 T V z0 zv u0) ≤ A₀+K*E₀+D*W₀ ∧
    newtonDirectionSize (directionq S U yv tq-directionq T V zv uq) ≤ Aq+K*Eq+D*Wq := by
  have hD := (norm_nonneg _).trans hDv
  have hE₀' := (norm_nonneg _).trans hE₀
  have hEq' := (norm_nonneg _).trans hEq
  have hW₀' := (norm_nonneg _).trans hW₀
  have hWq' := (norm_nonneg _).trans hWq
  have hK' : 0 ≤ K := by linarith
  have he₀ := mul_le_mul_of_nonneg_right hK hE₀'
  have heq := mul_le_mul_of_nonneg_right hK hEq'
  have hw₀ := mul_nonneg hD hW₀'
  have hwq := mul_nonneg hD hWq'
  have hh₀ : A₀ ≤ A₀+K*E₀+D*W₀ := by nlinarith [mul_nonneg hK' hE₀']
  have hhq : Aq ≤ Aq+K*Eq+D*Wq := by nlinarith [mul_nonneg hK' hEq']
  constructor
  · exact (newtonDirectionSize_le _ _).2
      ⟨newton_affine_row_sum_difference hKv hDv hW₀ hE₀ hf,
        newton_affine_row_sum_difference hKy hDy hW₀ hE₀ hy, ht₀.trans hh₀,
        complex_affine_difference hKm hDm hW₀ hE₀ hm, hE₀.trans (by nlinarith)⟩
  · refine (newtonDirectionSize_le _ _).2 ⟨?_,?_,htq.trans hhq,?_,hEq.trans (by nlinarith)⟩
    · change ‖U.vq • S.fastv.val - V.vq • T.fastv.val‖ ≤ _
      exact (strip_smul_comparison hKv hDv hWq hEq).trans (by linarith)
    · change ‖U.vq • yv.val+1-(V.vq • zv.val+1)‖ ≤ _
      rw [add_sub_add_right_eq_sub]
      exact (strip_smul_comparison hKy hDy hWq hEq).trans (by linarith)
    · exact (complex_scaled_difference hKm hDm hWq hEq).trans (by linarith)

#print axioms newton_direction_affine_combination_rotation
#print axioms newton_top_directions_rotation

end
end CoupledNewtonData
end BasinCrisis
