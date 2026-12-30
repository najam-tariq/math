import NT.DynamicalSystems.BasinCrisis.NewtonTubeIteration

namespace BasinCrisis

noncomputable section

/-- Pick a strictly positive starting perturbation tolerance from
the available tube radius and the per-step correction budget. The
factor two accommodates the larger of the two reference-seed
residual estimates. -/
theorem newton_room_for_seed {r A b B : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hb : 1 ≤ b) (hB : 0 ≤ B) :
    ∃ q σ : ℝ, 0 < q ∧ q ≤ 1/2 ∧ 0 < σ ∧ σ ≤ 1/8 ∧
      (B/(A*b))*q/(1-q) ≤ r ∧ 2*σ ≤ newtonTolerance A b q 0 := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let D := B/(A*b)
  have hD : 0 ≤ D := div_nonneg hB (mul_pos hA hb₀).le
  let q := min (1/2:ℝ) (r/(2*(D+1)))
  have hden : 0 < 2*(D+1) := by positivity
  have hq : 0 < q := lt_min (by norm_num) (div_pos hr hden)
  have hq₁ : q ≤ 1/2 := min_le_left _ _
  have hgap : 0 < 1-q := by linarith
  have hcap : q*(2*(D+1)) ≤ r := (le_div_iff₀ hden).1 (min_le_right _ _)
  have hroom : D*q/(1-q) ≤ r := by
    calc
      _ ≤ D*q/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 2*D*q := by ring
      _ ≤ r := by linarith
  let σ := min (1/8:ℝ) (q/(2*A*b))
  have hσ : 0 < σ := lt_min (by norm_num) (div_pos hq (by positivity))
  refine ⟨q,σ,hq,hq₁,hσ,min_le_left _ _,hroom,?_⟩
  unfold newtonTolerance
  simp only [pow_zero,zero_add,pow_one]
  have hσB : σ ≤ q/(2*A*b) := min_le_right _ _
  exact ((mul_le_mul_of_nonneg_left hσB (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by field_simp)

/-- Pair residuals in the product norm: the common smallness
threshold is checked by bounding the larger residual, not their
sum. -/
theorem newton_seed_pair_bound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {u : X} {v : Y} {σ : ℝ} (h₁ : ‖u‖ ≤ σ) (h₂ : ‖v‖ ≤ 2*σ) :
    ‖(u,v)‖ ≤ 2*σ := by
  have hσ : 0 ≤ σ := (norm_nonneg _).trans h₁
  rw [Prod.norm_def]
  exact max_le (h₁.trans (by linarith)) h₂

#print axioms newton_room_for_seed
#print axioms newton_seed_pair_bound

end
end BasinCrisis
