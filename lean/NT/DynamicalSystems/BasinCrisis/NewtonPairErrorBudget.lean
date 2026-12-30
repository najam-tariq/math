import NT.DynamicalSystems.BasinCrisis.NewtonRowsRealized
import NT.DynamicalSystems.BasinCrisis.NewtonStepLosses
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientTaylor

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem budget_three {K E a b c : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E) (n : ℕ)
    (ha : a ≤ K^n*E) (hb : b ≤ K^n*E) (hc : c ≤ K^n*E) :
    a+b+c ≤ K^(n+2)*E :=
  (add_le_add ((add_le_add ha hb).trans (budget_double hK hE n))
    (hc.trans (budget_weight_mono hK hE (Nat.le_succ _)))).trans
      (budget_double hK hE (n+1))

/-- A solved step in physical coordinates. Its three state
coordinates, together with the two physical parameter increments,
share the same maximum-norm budget. -/
theorem newton_joint_increment_bound {s K E C : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E)
    (p : NewtonDirections (NewtonAnalytic s)) (hp : newtonDirectionSize p ≤ K^46*E)
    (z : fourierStrip s) (M : NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec)
    (hC : 0 ≤ C) (hC' : C ≤ K)
    (hM : ∀ a, ‖M a‖ ≤ C*‖a‖) :
    ‖((M (newtonDirectionAt p z),p.2.2.2.1,p.2.2.2.2):NewtonParameterizedState)‖ ≤ K^49*E := by
  have hs := (newtonDirectionSize_le _ _).1 hp
  have hξ := (newtonDirectionAt_norm p z).trans hp
  have hm := mul_le_mul hC' hξ (norm_nonneg _) (by linarith)
  have hMv := (hM (newtonDirectionAt p z)).trans (hm.trans_eq (show K*(K^46*E)=K^47*E by ring))
  change max ‖M (newtonDirectionAt p z)‖ (max ‖p.2.2.2.1‖ ‖p.2.2.2.2‖) ≤ K^49*E
  exact max_le (hMv.trans (budget_weight_mono hK hE (by decide)))
    (max_le (hs.2.2.2.1.trans (budget_weight_mono hK hE (by decide)))
      (hs.2.2.2.2.trans (budget_weight_mono hK hE (by decide))))

/-- Bound the error factors in the literal conjugacy update. The
first two factors are the lost-strip derivative of the old defect and
the scale residual. The final term is the joint ambient Taylor error. -/
theorem newton_conjugacy_budget {K E x Δold d C L ρ : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hx₀ : 0 ≤ x) (hΔ₀ : 0 ≤ Δold) (hd₀ : 0 ≤ d) (_hC₀ : 0 ≤ C) (_hL₀ : 0 ≤ L) (hρ₀ : 0 ≤ ρ)
    (hx : x ≤ K^46*E) (hΔ : Δold ≤ K*E) (hd : d ≤ E)
    (hC : C ≤ K) (hL : L ≤ K) (hρ : ρ ≤ K^49*E) :
    x*Δold + 2*C*d*x + L*ρ^2 ≤ K^101*E^2 := by
  have hK₀ : 0 ≤ K := by linarith
  have he : 0 ≤ E^2 := sq_nonneg E
  have h₁ : x*Δold ≤ K^47*E^2 :=
    (mul_le_mul hx hΔ hΔ₀ (by positivity)).trans_eq (by ring)
  have h2C : 2*C ≤ K^2 := by nlinarith [mul_le_mul_of_nonneg_right hK hK₀]
  have h₂ : 2*C*d*x ≤ K^48*E^2 :=
    (mul_le_mul (mul_le_mul h2C hd hd₀ (by positivity)) hx hx₀ (by positivity)).trans_eq (by ring)
  have hρ₂ : ρ^2 ≤ (K^49*E)^2 := by gcongr
  have h₃ : L*ρ^2 ≤ K^99*E^2 :=
    (mul_le_mul hL hρ₂ (sq_nonneg _) hK₀).trans_eq (by ring)
  exact budget_three hK he 99
    (h₁.trans (budget_weight_mono hK he (by decide)))
    (h₂.trans (budget_weight_mono hK he (by decide))) h₃

/-- Turn a quadratic ambient Taylor prediction and a Cauchy tangent
change into the two budgets for the actual moving frame columns. -/
theorem newton_moving_frame_budget {K ρ C L a : ℝ} (hK : 2 ≤ K)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1) (hC : C ≤ K) (hL : L ≤ K) (ha : a ≤ K*ρ) :
    max a (C*ρ+L*ρ^2) ≤ K^2*ρ ∧ L*ρ^2 ≤ K*ρ^2 := by
  have hK₀ : 0 ≤ K := by linarith
  have hc := mul_le_mul_of_nonneg_right hC hρ₀
  have hl := mul_le_mul_of_nonneg_right hL (sq_nonneg ρ)
  have hp : K*ρ^2 ≤ K*ρ :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hρ hρ₀]) hK₀
  have hcap : 2*K*ρ ≤ K^2*ρ := by
    have h := mul_le_mul_of_nonneg_right hK (mul_nonneg hK₀ hρ₀)
    nlinarith
  refine ⟨max_le ?_ ?_,hl⟩
  · exact ha.trans (by nlinarith)
  · linarith

/-- The logarithmic defect uses the same joint increment as the
conjugacy error. Its apparent extra loss is only the derivative
loss in the tangent change, and is absorbed by a fixed power. -/
theorem newton_scale_budget {K E ρ B d e : ℝ}
    (hK : 2 ≤ K) (_hE : 0 ≤ E) (hρ₀ : 0 ≤ ρ)
    (hB₀ : 0 ≤ B) (hd₀ : 0 ≤ d) (he₀ : 0 ≤ e)
    (hB : B ≤ K) (hd : d ≤ K^2*ρ) (he : e ≤ K*ρ^2) (hρ : ρ ≤ K^49*E) :
    8*((3+6*B)*d)^2 + (5/3)*((6+12*B)*d^2+(3+6*B)*e) ≤ K^114*E^2 := by
  have hK₀ : 0 ≤ K := by linarith
  have hp3 : 8 ≤ K^3 := by
    simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hK 3
  have h4 : 3+6*B ≤ K^4 := by
    change 3+6*B ≤ K^(3+1)
    rw [pow_succ]
    have hf := mul_le_mul_of_nonneg_right hp3 hK₀
    linarith
  have h5 : 6+12*B ≤ K^5 := by
    change 6+12*B ≤ K^(4+1)
    rw [pow_succ]
    have hh : 2*(3+6*B) ≤ K^4*K :=
      mul_le_mul_of_nonneg_left hK (pow_nonneg hK₀ _) |>.trans' (by linarith [h4])
    linarith
  have hD : (3+6*B)*d ≤ K^6*ρ :=
    (mul_le_mul h4 hd hd₀ (pow_nonneg hK₀ _)).trans_eq (by ring)
  have hDsq : ((3+6*B)*d)^2 ≤ (K^6*ρ)^2 := by gcongr
  have h₁ : 8*((3+6*B)*d)^2 ≤ K^15*ρ^2 :=
    (mul_le_mul hp3 hDsq (sq_nonneg _) (pow_nonneg hK₀ _)).trans_eq (by ring)
  have hdsq : d^2 ≤ (K^2*ρ)^2 := by gcongr
  have h₂ : (6+12*B)*d^2 ≤ K^9*ρ^2 :=
    (mul_le_mul h5 hdsq (sq_nonneg _) (pow_nonneg hK₀ _)).trans_eq (by ring)
  have h₃ : (3+6*B)*e ≤ K^5*ρ^2 :=
    (mul_le_mul h4 he he₀ (pow_nonneg hK₀ _)).trans_eq (by ring)
  have h₂₃ : (6+12*B)*d^2+(3+6*B)*e ≤ K^10*ρ^2 :=
    (add_le_add h₂ (h₃.trans (budget_weight_mono hK (sq_nonneg ρ) (by decide)))).trans
      (budget_double hK (sq_nonneg ρ) 9)
  have hRest : (5/3)*((6+12*B)*d^2+(3+6*B)*e) ≤ K^11*ρ^2 :=
    (mul_le_mul (by linarith : (5/3:ℝ)≤K) h₂₃ (by positivity) hK₀).trans_eq (by ring)
  have hsum : _ ≤ K^16*ρ^2 :=
    (add_le_add h₁ (hRest.trans (budget_weight_mono hK (sq_nonneg ρ) (by decide)))).trans
      (budget_double hK (sq_nonneg ρ) 15)
  have hρsq : ρ^2 ≤ (K^49*E)^2 := by gcongr
  exact hsum.trans ((mul_le_mul_of_nonneg_left hρsq (pow_nonneg hK₀ _)).trans_eq (by ring))

#print axioms newton_joint_increment_bound
#print axioms newton_conjugacy_budget
#print axioms newton_moving_frame_budget
#print axioms newton_scale_budget

end
end CoupledNewtonData
end BasinCrisis
