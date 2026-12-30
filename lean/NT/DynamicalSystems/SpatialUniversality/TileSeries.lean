import Mathlib

namespace FeigenbaumSpatial

open Set Filter
noncomputable section

private def pulse (e w R : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => e
  | n+1 => fun x => w x * pulse e w R n (R x)

/-- A uniformly convergent correction to a trial derivative. Points whose
entire backward orbit misses the error keep their prescribed slopes. -/
theorem continuous_correction {e w R : ℝ → ℝ}
    (he : Continuous e) (hw : Continuous w) (hR : Continuous R)
    (hb : ∀ x, |w x| ≤ 2/3) (hz : ∀ x, x ∉ Icc (0:ℝ) 1 → e x=0)
    (S : Set ℝ) (hS : MapsTo R S S) (h0 : ∀ x∈S, e x=0) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x, u x=e x+w x*u (R x)) ∧ ∀ x∈S, u x=0 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    he.continuousOn
  have hpos : 0≤B := (norm_nonneg _).trans (hB 0 (by norm_num))
  have hu : Summable (fun n : ℕ => ((2:ℝ)/3)^n * B) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)).mul_right B
  have hbound (n : ℕ) (x : ℝ) : ‖pulse e w R n x‖ ≤ ((2:ℝ)/3)^n*B := by
    induction n generalizing x with
    | zero =>
      simp only [pulse,pow_zero,one_mul]
      by_cases hx : x∈Icc (0:ℝ) 1
      · exact hB x hx
      · rw [hz x hx,norm_zero]
        exact hpos
    | succ n ih =>
      rw [pulse,norm_mul,Real.norm_eq_abs (w x),pow_succ',mul_assoc]
      exact mul_le_mul (hb x) (ih _) (norm_nonneg _) (by norm_num)
  have hcont (n : ℕ) : Continuous (pulse e w R n) := by
    induction n with
    | zero => exact he
    | succ n ih => exact hw.mul (ih.comp hR)
  refine ⟨fun x => ∑' n, pulse e w R n x,continuous_tsum hcont hu hbound,?_,?_⟩
  · intro x
    have hsum := Summable.of_norm_bounded hu (fun n => hbound n x)
    dsimp only
    rw [hsum.tsum_eq_zero_add]
    simp only [pulse,tsum_mul_left]
  · intro x hx
    have hzero (n : ℕ) : pulse e w R n x=0 := by
      induction n generalizing x with
      | zero => exact h0 x hx
      | succ n ih => simp only [pulse,ih _ (hS hx),mul_zero]
    simp [hzero]

#print axioms continuous_correction
end
end FeigenbaumSpatial
