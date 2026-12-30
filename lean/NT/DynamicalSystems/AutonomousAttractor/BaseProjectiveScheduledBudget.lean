import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingHistoryChoices

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- Remaining room for the ratios of the early marks and all
scheduled marks already appended by step j. -/
def scheduledRatioBudget (j : ℕ) : ℝ :=
  1/40 + (1/256)*(1-((2:ℝ)⁻¹)^j)

/-- The extra mark at step j pays exactly the increment of the
geometric budget. -/
theorem scheduledRatioBudget_succ (j : ℕ) :
    scheduledRatioBudget j+(1/512)*((2:ℝ)⁻¹)^j = scheduledRatioBudget (j+1) := by
  unfold scheduledRatioBudget
  rw [pow_succ]
  ring

theorem scheduledRatioBudget_le (j : ℕ) : scheduledRatioBudget j ≤ 1/30 := by
  unfold scheduledRatioBudget
  have h : 0 ≤ ((2:ℝ)⁻¹)^j := by positivity
  linarith only [h]

theorem scheduledRatioBudget_add {j n : ℕ} {R : ℝ}
    (hn : 2 ≤ n) (hR : R ≤ scheduledRatioBudget j) :
    R + ((n+2:ℕ):ℝ)/((2*scaleGapMultiplier j*n+1:ℕ):ℝ) ≤ scheduledRatioBudget (j+1) := by
  rw [←scheduledRatioBudget_succ]
  exact add_le_add hR (by simpa only [one_div] using
    (scaleGap_ratio_bound j n (2*scaleGapMultiplier j*n) hn (Nat.le_succ _)))

theorem squareHorizon_base_le (A j : ℕ) (hA : 2 ≤ A) :
    A ≤ squareHorizon A j := by
  have hj : 1 ≤ (2:ℕ)^j := Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ)<2) j)
  have h : A ≤ A*2^j := by
    simpa only [mul_one] using Nat.mul_le_mul_left A hj
  exact h.trans (squareHorizon_ge_linear A j hA)

theorem SquareScheduleReturn.succ_le_horizon {A j n : ℕ}
    (hA : 65536 ≤ A) (h : SquareScheduleReturn A j n) :
    n+1 ≤ squareHorizon A (j+1) := by
  have hK : 512 ≤ scaleGapMultiplier j := by
    unfold scaleGapMultiplier
    have hj : 1 ≤ (2:ℕ)^j := Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ)<2) j)
    simpa only [mul_one] using Nat.mul_le_mul_left 512 hj
  have hN : 2 ≤ n := by
    have := (squareHorizon_return_lower A j hA).trans h.1
    have hA' := squareHorizon_base_le A j (by omega)
    omega
  have h₂ : 1024*n ≤ squareHorizon A (j+1) :=
    (Nat.mul_le_mul_right n (by omega : 1024 ≤ 2*scaleGapMultiplier j)).trans h.2
  omega

/-- The existing return keeps the total length of the marked
windows small compared with the next squared horizon. The same
inequality pays the strip's whole-tail bound and the next
selector's sum-of-radii budget. -/
theorem scheduled_mark_budget {A j n total : ℕ}
    (hA : 65536 ≤ A) (h : SquareScheduleReturn A j n)
    (htotal : total ≤ 2*squareHorizon A j) :
    60*(total+(n+2)) ≤ squareHorizon A (j+1) := by
  have hK : 512 ≤ scaleGapMultiplier j := by
    unfold scaleGapMultiplier
    have hj : 1 ≤ (2:ℕ)^j := Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ)<2) j)
    simpa only [mul_one] using Nat.mul_le_mul_left 512 hj
  have hN : 1024*n ≤ squareHorizon A (j+1) :=
    (Nat.mul_le_mul_right n (by omega : 1024 ≤ 2*scaleGapMultiplier j)).trans h.2
  have hH : 65536 ≤ squareHorizon A j := hA.trans (squareHorizon_base_le A j (by omega))
  have hH' : 1024*(2*squareHorizon A j+2) ≤ squareHorizon A (j+1) := by
    rw [squareHorizon_succ,pow_two]
    calc
      _ ≤ 4096*squareHorizon A j := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  omega

theorem scheduledPersistence_anti (b c : ℝ) (hb : 24 ≤ b) (hc : 0 ≤ c) {A j : ℕ}
    (hA : 65536 ≤ A) :
    8*c*(b⁻¹)^(squareHorizon A (j+1)) ≤ 8*c*(b⁻¹)^(squareHorizon A j) := by
  have hb₀ : 0 < b := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hH : A ≤ squareHorizon A j := squareHorizon_base_le A j (by omega)
  rw [squareHorizon_succ,pow_two]
  simpa only [one_mul] using Nat.mul_le_mul_right (squareHorizon A j) (by omega : 1 ≤ squareHorizon A j)

#print axioms scheduledRatioBudget_succ
#print axioms scheduledRatioBudget_le
#print axioms scheduledRatioBudget_add
#print axioms squareHorizon_base_le
#print axioms SquareScheduleReturn.succ_le_horizon
#print axioms scheduled_mark_budget
#print axioms scheduledPersistence_anti

end
end AutonomousStrange.BaseProjective
