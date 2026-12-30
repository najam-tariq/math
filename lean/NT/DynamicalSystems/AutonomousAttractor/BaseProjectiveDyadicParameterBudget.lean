import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveRelativeExclusionStep
import Mathlib.Analysis.SpecificLimits.Basic

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- A stage-independent lower bound on the grid parameter from
lower bounds on length, mixed radius, speed gap, and loss fraction
and an upper bound on the exclusion horizon. -/
theorem relative_grid_radius_lower
    {d e κ η d₀ e₀ κ₀ η₀ : ℝ} {T T₀ : ℕ}
    (hd₀ : 0 < d₀) (hκ₀ : 0 < κ₀) (hη₀ : 0 < η₀)
    (hd : d₀ ≤ d) (he : e₀ ≤ e) (hκ : κ₀ ≤ κ) (hη : η₀ ≤ η) (hT : T ≤ T₀) :
    min (d₀/2) (min e₀ (κ₀*d₀/(2+1024*(T₀:ℝ)/η₀))) ≤
      min (d/2) (min e (κ*d*η/(2*η+1024*(T:ℝ)))) := by
  have hp : 0 < η := hη₀.trans_le hη
  have hratio : (T:ℝ)/η ≤ (T₀:ℝ)/η₀ := by
    have hcast : (T:ℝ)≤(T₀:ℝ) := by exact_mod_cast hT
    exact (div_le_div_of_nonneg_right hcast hp.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη₀ hη)
  have hden : 2+1024*(T:ℝ)/η ≤ 2+1024*(T₀:ℝ)/η₀ := by
    rw [mul_div_assoc,mul_div_assoc]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hratio (by norm_num))
  have hn : κ₀*d₀ ≤ κ*d := mul_le_mul hκ hd hd₀.le (hκ₀.trans_le hκ).le
  refine min_le_min (div_le_div_of_nonneg_right hd (by norm_num))
    (min_le_min he ?_)
  calc
    _ ≤ κ₀*d₀/(2+1024*(T:ℝ)/η) :=
      div_le_div_of_nonneg_left (mul_nonneg hκ₀.le hd₀.le) (by positivity) hden
    _ ≤ κ*d/(2+1024*(T:ℝ)/η) := div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp

/-- A fixed summable allowance for relative parameter losses. -/
def dyadicStageLoss (j : ℕ) : ℝ≥0∞ := (4:ℝ≥0∞)⁻¹*((2:ℝ≥0∞)⁻¹)^j

theorem dyadicStageLoss_sum : (∑' j,dyadicStageLoss j) = (2:ℝ≥0∞)⁻¹ := by
  unfold dyadicStageLoss
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  calc
    _ = (2*2:ℝ≥0∞)⁻¹*2 := by norm_num
    _ = _ := by
      rw [ENNReal.mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one] <;> simp

/-- If each stage meets its dyadic fractional allowance, the
intersection has positive measure without a branch count factor. -/
theorem retained_parameter_branch_pos_of_dyadic_losses {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (N : ℕ→ℕ) (cell : ∀ j, Fin (N j)→Set X)
    (hmeas : ∀ j i, MeasurableSet (cell j i))
    (hp : ∀ j, Pairwise (fun i k => Disjoint (cell j i) (cell j k)))
    (hdown : ∀ j, (⋃ i,cell (j+1) i)⊆⋃ i,cell j i)
    (h₀ : μ (⋃ i,cell 0 i)≠0) (hfin : μ (⋃ i,cell 0 i)≠∞)
    (hstep : ∀ j i, μ (cell j i \ ⋃ k,cell (j+1) k) ≤ dyadicStageLoss j*μ (cell j i)) :
    0 < μ (⋂ j,⋃ i,cell j i) := by
  apply retained_parameter_branch_pos_of_relative_losses μ N cell dyadicStageLoss hmeas hp hdown h₀ hfin hstep
  rw [dyadicStageLoss_sum]
  exact ENNReal.inv_lt_one.mpr (by norm_num)

#print axioms relative_grid_radius_lower
#print axioms dyadicStageLoss_sum
#print axioms retained_parameter_branch_pos_of_dyadic_losses

end
end AutonomousStrange.BaseProjective
