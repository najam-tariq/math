import NT.DynamicalSystems.BasinCrisis.NewtonFixedLiteralThirdPivot

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set Filter Metric
open scoped Topology
noncomputable section

theorem newtonGapCost_antitone_source {s₀ s V γ : ℝ} {n : ℕ}
    (hV : V < s₀) (hs : s₀ ≤ s) (hγ : 0 < γ) :
    newtonGapCost s V n γ ≤ newtonGapCost s₀ V n γ := by
  unfold newtonGapCost
  have ha : 0 ≤ newtonCohomologyLossConstant n γ := by
    unfold newtonCohomologyLossConstant
    positivity
  have hp : 0 < s₀-V := sub_pos.mpr hV
  exact div_le_div_of_nonneg_left ha (pow_pos hp _) (pow_le_pow_left₀ hp.le (sub_le_sub_right hs _) _)

theorem literalFreeDirectionBudget_antitone_source {s₀ s V T ε ρ γ : ℝ} {n : ℕ}
    (hV : V < s₀) (hs : s₀ ≤ s) (hγ : 0 < γ) (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    literalFreeDirectionBudget s V T ε ρ γ n ≤ literalFreeDirectionBudget s₀ V T ε ρ γ n := by
  have hf : 0 ≤ fixedSlowAngularCost ε := by unfold fixedSlowAngularCost; positivity
  have h := mul_le_mul_of_nonneg_right (newtonGapCost_antitone_source (n:=n) hV hs hγ) hf
  unfold literalFreeDirectionBudget fixedFreeDirectionCost
  exact mul_le_mul_of_nonneg_right (by linarith [h]) (by positivity)

theorem literalTangentPivotCost_antitone_source {s₀ s V ε γ : ℝ} {n : ℕ}
    (hV : V < s₀) (hs : s₀ ≤ s) (hγ : 0 < γ) (hε : 0 < ε) :
    fixedTangentPivotCost ε (newtonGapCost s V n γ) ≤
      fixedTangentPivotCost ε (newtonGapCost s₀ V n γ) := by
  have hf : 0 ≤ fixedSlowAngularCost ε := by unfold fixedSlowAngularCost; positivity
  have h := mul_le_mul_of_nonneg_right (newtonGapCost_antitone_source (n:=n) hV hs hγ) hf
  unfold fixedTangentPivotCost
  linarith

set_option maxHeartbeats 1700000 in
/-- One positive radius works for all active outer strips above a fixed
lower width. Only the prescribed fixed interior gaps enter the third
pivot comparison. -/
theorem literal_uniform_pivot_room {s₀ V T H ε C γ : ℝ} {n : ℕ}
    (hV : V < s₀) (hHT : H < T) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/16 ∧
      ∀ (s ρ e : ℝ), s₀ ≤ s → 0 ≤ ρ → ρ ≤ b → 0 ≤ e → e ≤ b →
        (6+4*ε)*ρ ≤ 1 ∧ 4*((6+4*ε)*ρ) ≤ ε ∧
        fixedTangentPivotCost ε (newtonGapCost s V n γ)*((6+4*ε)*ρ) ≤ 1/2 ∧
        ambientPurePivotError T H ε (2*ρ) C (2*ρ) e e (2*ρ) +
          literalLogResponseCost T H ρ C*literalFreeDirectionBudget s V T ε ρ γ n ≤ ε := by
  let S (z : ℝ × ℝ) := (6+4*ε)*z.1
  let F (z : ℝ × ℝ) := 4*S z
  let G (z : ℝ × ℝ) := fixedTangentPivotCost ε (newtonGapCost s₀ V n γ)*S z
  let J (z : ℝ × ℝ) := ambientPurePivotError T H ε (2*z.1) C (2*z.1) z.2 z.2 (2*z.1) +
    literalLogResponseCost T H z.1 C*literalFreeDirectionBudget s₀ V T ε z.1 γ n
  let U : Set (ℝ × ℝ) := {z | S z < 1} ∩ {z | F z < ε} ∩ {z | G z < 1/2} ∩ {z | J z < ε}
  have hS : Continuous S := continuous_const.mul continuous_fst
  have hF : Continuous F := continuous_const.mul hS
  have hG : Continuous G := continuous_const.mul hS
  have hJ : Continuous J := by
    unfold J ambientPurePivotError literalLogResponseCost literalFreeDirectionBudget
    fun_prop
  have hOpen : IsOpen U :=
    (((isOpen_lt hS continuous_const).inter (isOpen_lt hF continuous_const)).inter
      (isOpen_lt hG continuous_const)).inter (isOpen_lt hJ continuous_const)
  have h0 : (0:ℝ×ℝ) ∈ U := by
    have hS₀ : S 0 = 0 := mul_zero _
    have hF₀ : F 0 = 0 := by simp [F,hS₀]
    have hG₀ : G 0 = 0 := by simp [G,hS₀]
    have hJ₀ : J 0 = 0 := by
      simp [J,ambientPurePivotError,literalLogResponseCost,literalFreeDirectionBudget]
    change ((S 0 < 1 ∧ F 0 < ε) ∧ G 0 < 1/2) ∧ J 0 < ε
    rw [hS₀,hF₀,hG₀,hJ₀]
    exact ⟨⟨⟨by norm_num,hε⟩,by norm_num⟩,hε⟩
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds h0)
  let b := min (1/16:ℝ) (r/2)
  have hb : 0 < b := lt_min (by norm_num) (half_pos hr)
  have hbr : b < r := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨b,hb,min_le_left _ _,?_⟩
  intro s ρ e hss hρ hρb he heb
  have hball : (ρ,e) ∈ ball (0:ℝ×ℝ) r := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hρ,abs_of_nonneg he]
    exact (max_le hρb heb).trans_lt hbr
  have hgood : ((S (ρ,e) < 1 ∧ F (ρ,e) < ε) ∧ G (ρ,e) < 1/2) ∧ J (ρ,e) < ε :=
    hBall hball
  have tg := literalTangentPivotCost_antitone_source (n:=n) hV hss hγ hε
  have tf := literalFreeDirectionBudget_antitone_source (n:=n) (T:=T) hV hss hγ hε hρ
  refine ⟨hgood.1.1.1.le,hgood.1.1.2.le,
    (mul_le_mul_of_nonneg_right tg (by positivity)).trans hgood.1.2.le,?_⟩
  exact (add_le_add (le_refl (ambientPurePivotError T H ε (2*ρ) C (2*ρ) e e (2*ρ)))
    (mul_le_mul_of_nonneg_left tf (literalLogResponseCost_nonneg (C:=C) hHT hρ))).trans hgood.2.le

#print axioms newtonGapCost_antitone_source
#print axioms literal_uniform_pivot_room

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
