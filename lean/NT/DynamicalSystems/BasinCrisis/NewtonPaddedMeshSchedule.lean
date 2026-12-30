import NT.DynamicalSystems.BasinCrisis.NewtonFiveStripMesh
import NT.DynamicalSystems.BasinCrisis.NewtonRestartBudget
import NT.DynamicalSystems.BasinCrisis.NewtonPairedMesh

namespace BasinCrisis
namespace CoupledNewtonData

open Filter
open scoped Topology
noncomputable section

/-- Choose the initial residual room and the geometric movement
allowance. The factor two at restart is absorbed without changing
the original local solve budget. -/
theorem newton_padded_mesh_schedule {D K₀ a : ℝ} (hD : 0 < D) (hK₀ : 2 ≤ K₀) (ha : 1 ≤ a) :
    ∃ (σ₀ : ℝ) (E : ℕ → ℝ) (movement : ℕ → ℝ),
      0 < σ₀ ∧ σ₀ ≤ 1/8 ∧ 2*σ₀ ≤ E 0 ∧ (∀ i, 0 ≤ E i) ∧ Tendsto E atTop (𝓝 0) ∧
      (∀ i, 0 ≤ movement i) ∧ Summable movement ∧ (∑' i, movement i) ≤ D ∧
      (∀ i, (K₀*a^i)^50*E i ≤ movement i) ∧
      (∀ i, 2*((K₀*a^i)^114*(E i)^2) ≤ E (i+1)) := by
  let L₀ := 2*K₀
  let A := L₀^114
  let b := a^114
  let B := L₀^50
  have hKpos : 0 < K₀ := by linarith
  have hL : 0 < L₀ := by dsimp [L₀]; positivity
  have hA : 0 < A := pow_pos hL _
  have hb : 1 ≤ b := one_le_pow₀ ha
  have hB : 0 ≤ B := pow_nonneg hL.le _
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨q,σ,hq,hq₁,hσ,hσ₁,hRoom,hInit⟩ := newton_room_for_seed hD hA hb hB
  have hq₂ : q < 1 := by linarith
  let E (i : ℕ) := newtonTolerance A b q i
  let movement (i : ℕ) := (B/(A*b))*q^(i+1)
  have hE (i : ℕ) : 0 ≤ E i := by unfold E newtonTolerance; positivity
  have hMove (i : ℕ) : 0 ≤ movement i := by unfold movement; positivity
  have hSum := newtonGeometric_displacement_sum (div_nonneg hB (mul_pos hA hbpos).le) hq.le hq₂
  refine ⟨σ,E,movement,hσ,hσ₁,hInit,hE,?_,hMove,hSum.summable,
    hSum.tsum_eq.trans_le hRoom,?_,?_⟩
  · have hqLim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₂
    have hBound : Tendsto (fun i : ℕ => (1/A)*q^(i+1)) atTop (𝓝 0) := by
      have h := hqLim.const_mul ((1/A)*q)
      convert h using 1
      · funext i
        rw [pow_succ]
        ring
      · rw [mul_zero]
    exact squeeze_zero hE (newtonTolerance_geometric hA hb hq.le hq₂.le) hBound
  · intro i
    have h₁ : (K₀*a^i)^50 ≤ (L₀*a^i)^50 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by dsimp [L₀]; linarith)
        (pow_nonneg (zero_le_one.trans ha) _)) _
    have h₂ : (L₀*a^i)^50 ≤ B*b^i := by
      simpa only [max_eq_right (show 50 ≤ 114 by decide)] using
        (newtonMesh_common_loss hL.le ha i 50 114).2.1
    exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) (hE i)).trans
      (newtonTolerance_correction hA hbpos hB hq.le hq₂.le i)
  · intro i
    have h₁ := paired_restart_budget_pad (E:=E i) (by
      have he := one_le_pow₀ (n:=i) ha
      calc
        2 ≤ K₀ := hK₀
        _ ≤ K₀*a^i := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hKpos.le)
    have h₂ : (2*(K₀*a^i))^114 = A*b^i := by
      rw [show 2*(K₀*a^i) = L₀*a^i by unfold L₀; ring]
      exact (newtonMesh_common_loss hL.le ha i 114 114).1
    exact h₁.trans_eq (by rw [h₂]; exact newtonTolerance_succ hA hbpos i)

#print axioms newton_padded_mesh_schedule

end
end CoupledNewtonData
end BasinCrisis
