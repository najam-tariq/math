import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshBudgets

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter NewtonOldState
open scoped Topology
noncomputable section

private theorem literal_log_cost_mono_radius {T H ρ ρ' C : ℝ}
    (hHT : H < T) (hρ : ρ ≤ ρ') :
    literalLogResponseCost T H ρ C ≤ literalLogResponseCost T H ρ' C := by
  unfold literalLogResponseCost
  have hn : 0 ≤ max (2/((T-H)/2)) (8*C) :=
    (div_nonneg (by norm_num) (half_pos (sub_pos.mpr hHT)).le).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right (by linarith) hn

set_option maxHeartbeats 1700000 in
/-- Choose the mesh cost and initial room once. The coefficient and
Hessian smallness radius is independent of the active strip and the
current displacement within its prescribed allowance. -/
theorem choose_literal_mesh_budgets {s w ε C D γ : ℝ} {n : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 < D) (hγ : 0 < γ) :
    ∃ b σ₀ : ℝ, 0 < b ∧ b ≤ 1/16 ∧ 0 < σ₀ ∧ σ₀ ≤ 1/8 ∧
      ∀ ρ σ₂ : ℝ, 0 ≤ ρ → ρ ≤ b → 0 ≤ σ₂ → σ₂+C*D ≤ b →
        ∃ K E movement : ℕ → ℝ,
          2*σ₀ ≤ E 0 ∧ NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement := by
  obtain ⟨b,hb,hb₁,hSmall⟩ := literal_uniform_pivot_room (s₀:=s) (V:=3*s/4)
    (T:=s/2) (H:=s/4) (C:=C) (n:=n) (by linarith) (by linarith) hγ hε
  obtain ⟨K₀,hK₀,hCost⟩ := newtonFive_cost_budget (s:=s) (ρ:=1/16) hw hγ hε (by norm_num) hC n
  let a : ℝ := 2^(n+1)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  obtain ⟨σ₀,E,movement,hσ,hσ₁,hInit,hE,hLim,hm,hSum,hD',hMove,hErr⟩ :=
    newton_padded_mesh_schedule hD (show 2 ≤ K₀ by linarith) ha
  refine ⟨b,σ₀,hb,hb₁,hσ,hσ₁,?_⟩
  intro ρ σ₂ hρ hρb hσ₂ hDr
  let K (i : ℕ) := K₀*a^i
  have hCst (i : ℕ) := hCost i
  have hlo (i : ℕ) : s ≤ newtonFiveWork s w i 0 :=
    (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le
  have hAct (i : ℕ) :
      literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤ K i :=
    (literal_log_cost_mono_radius (newtonFiveWork_lt hw i 2) (hρb.trans hb₁)).trans (hCst i).2.2.2.2.2.2
  have hTest (i : ℕ) : NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n := by
    have e := hSmall _ ρ σ₂ (hlo i) hρ hρb hσ₂ ((le_add_of_nonneg_right (mul_nonneg hC hD.le)).trans hDr)
    exact ⟨e.1,e.2.1,e.2.2.1⟩
  have hThird (i : ℕ) (d : ℝ) (hd : 0 ≤ d) (hdD : d ≤ D) :=
    (hSmall _ ρ (σ₂+C*d) (hlo i) hρ hρb (add_nonneg hσ₂ (mul_nonneg hC hd))
      ((add_le_add (le_refl σ₂) (mul_le_mul_of_nonneg_left hdD hC)).trans hDr)).2.2.2
  exact ⟨K,E,movement,hInit,hE,hLim,hm,hSum,hD',hMove,hErr,
    (fun i => (hCst i).1),(fun i => (hCst i).2.1),(fun i => (hCst i).2.2.1),
    (fun i => (hCst i).2.2.2.1),(fun i => (hCst i).2.2.2.2.1 2),
    (fun i => (hCst i).2.2.2.2.2.1),hAct,hTest,hThird⟩

#print axioms choose_literal_mesh_budgets

end
end CoupledNewtonData
end BasinCrisis
