import Mathlib

open Finset
open scoped BigOperators

namespace FixedDegree.Path

/-- Resistance distance along a path of 1000 edges. The endpoint edges
have resistance 3/2 (weight 2/3), and the interior edges unit resistance. -/
noncomputable def position (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j < 1000 then (j : ℝ) + 1/2 else 1001

def step (f : ℕ → ℝ) (j : ℕ) : ℝ := f (j+1) - f j
noncomputable def resistance (j : ℕ) : ℝ := step position j

theorem resistance_eq {j : ℕ} (hj : j < 1000) :
    resistance j = if j = 0 ∨ j = 999 then (3/2 : ℝ) else 1 := by
  by_cases h0 : j = 0
  · subst j
    norm_num [resistance, step, position]
  · by_cases h9 : j = 999
    · subst j
      norm_num [resistance, step, position]
    · have hj' : j+1 < 1000 := by omega
      simp [resistance,step,position,h0,h9,hj,hj']

theorem resistance_pos {j : ℕ} (hj : j < 1000) : 0 < resistance j := by
  rw [resistance_eq hj]
  split <;> norm_num

noncomputable def energy (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range 1000, step f j ^ 2 / resistance j

theorem energy_nonneg (f : ℕ → ℝ) : 0 ≤ energy f := by
  apply Finset.sum_nonneg
  intro i hi
  exact div_nonneg (sq_nonneg _) (resistance_pos (mem_range.mp hi)).le

theorem prefix_step (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, step f j = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,step]; ring

theorem step_suffix (f : ℕ → ℝ) (j n : ℕ) (hj : j ≤ n) :
    ∑ i ∈ Ico j n, step f i = f n - f j := by
  have h := sum_range_add_sum_Ico (step f) hj
  rw [prefix_step,prefix_step] at h
  linarith

noncomputable def lin (u v : ℝ) (j : ℕ) : ℝ :=
  u + ((v-u)/1001) * position j

noncomputable def residual (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  f j - lin (f 0) (f 1000) j

@[simp] theorem lin_zero (u v : ℝ) : lin u v 0 = u := by norm_num [lin,position]
@[simp] theorem lin_end (u v : ℝ) : lin u v 1000 = v := by norm_num [lin,position]
@[simp] theorem residual_zero (f : ℕ → ℝ) : residual f 0 = 0 := by simp [residual]
@[simp] theorem residual_end (f : ℕ → ℝ) : residual f 1000 = 0 := by simp [residual]

theorem step_decomp (f : ℕ → ℝ) (j : ℕ) :
    step f j = step (residual f) j + (f 1000 - f 0)/1001 * resistance j := by
  unfold resistance residual lin
  simp only [step]
  ring

theorem energy_decomp (f : ℕ → ℝ) :
    energy f = (f 1000 - f 0)^2/1001 + energy (residual f) := by
  let a : ℝ := (f 1000 - f 0)/1001
  have hpiece (j : ℕ) (hj : j ∈ range 1000) :
      step f j ^ 2 / resistance j =
      step (residual f) j ^ 2 / resistance j +
        (2*a*step (residual f) j + a^2*resistance j) := by
    rw [step_decomp]
    change (step (residual f) j + a * resistance j)^2 / resistance j = _
    field_simp [(resistance_pos (mem_range.mp hj)).ne']
    ring
  unfold energy
  rw [Finset.sum_congr rfl hpiece,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    prefix_step, residual_zero, residual_end]
  change _ = _
  have hr : (∑ j ∈ range 1000, resistance j) = 1001 := by
    unfold resistance
    rw [prefix_step]
    norm_num [position]
  rw [hr]
  dsimp [a]
  ring

theorem position_internal {j : ℕ} (hj : j ∈ Ico 1 1000) :
    position j = (j : ℝ) + 1/2 := by
  rcases mem_Ico.mp hj with ⟨h₁,h₂⟩
  simp [position, show j ≠ 0 by omega, h₂]

theorem position_between {j : ℕ} (hj : j ∈ Ico 1 1000) :
    0 < position j ∧ position j < 1001 := by
  rw [position_internal hj]
  have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
  have h₂ : (j : ℝ) ≤ 999 := by exact_mod_cast (show j ≤ 999 by have := (mem_Ico.mp hj).2; omega)
  constructor <;> linarith

theorem zero_end_point_bound (r : ℕ → ℝ) (h₀ : r 0 = 0) (h₁ : r 1000 = 0)
    {j : ℕ} (hj : j ∈ Ico 1 1000) :
    r j ^ 2 ≤ (position j * (1001-position j) / 1001) * energy r := by
  have hj' := (mem_Ico.mp hj).2
  have hp := position_between hj
  have hL := Finset.sq_sum_div_le_sum_sq_div (range j) (step r) (g := resistance)
    (fun i hi => resistance_pos ((mem_range.mp hi).trans hj'))
  have hR := Finset.sq_sum_div_le_sum_sq_div (Ico j 1000) (step r) (g := resistance)
    (fun i hi => resistance_pos (mem_Ico.mp hi).2)
  have hrL : ∑ i ∈ range j, resistance i = position j := by
    unfold resistance
    rw [prefix_step]
    norm_num [position]
  have hrR : ∑ i ∈ Ico j 1000, resistance i = 1001-position j := by
    unfold resistance
    rw [step_suffix _ _ _ hj'.le]
    norm_num [position]
  rw [prefix_step,h₀,sub_zero,hrL] at hL
  rw [step_suffix _ _ _ hj'.le,h₁,zero_sub,neg_sq,hrR] at hR
  have hEn := add_le_add hL hR
  rw [sum_range_add_sum_Ico _ hj'.le] at hEn
  have hc : 0 < 1001-position j := sub_pos.mpr hp.2
  have hfactor : 0 < position j * (1001-position j)/1001 :=
    div_pos (mul_pos hp.1 hc) (by norm_num)
  have he : r j ^ 2 / (position j * (1001-position j)/1001) =
      r j ^ 2 / position j + r j ^ 2 / (1001-position j) := by
    have hcomp : 0 < 1001-position j := sub_pos.mpr hp.2
    field_simp [hp.1.ne',hcomp.ne']
    ring
  rw [← he] at hEn
  exact ((div_le_iff₀ hfactor).mp hEn).trans_eq (mul_comm _ _)

private theorem sum_nat_real (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

private theorem sum_sq_real (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ)^2 =
      (n : ℝ) * ((n : ℝ)-1) * (2*(n : ℝ)-1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- Extend a sum on the interior by temporarily inserting its j=0 term. -/
theorem split_first (f : ℕ → ℝ) :
    f 0 + ∑ j ∈ Ico 1 1000, f j = ∑ j ∈ range 1000, f j := by
  have h := sum_range_add_sum_Ico f (show 1 ≤ (1000 : ℕ) by decide)
  simpa using h

theorem sum_position :
    ∑ j ∈ Ico 1 1000, position j / 1001 = 999 / 2 := by
  have h := split_first (fun j => ((j : ℝ)+1/2)/1001)
  have he : ∑ j ∈ Ico 1 1000, position j/1001 =
      ∑ j ∈ Ico (1 : ℕ) 1000, ((j : ℝ)+1/2)/1001 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [position_internal hj]
  rw [he]
  simp only [← Finset.sum_div,Finset.sum_add_distrib,sum_nat_real,sum_const,card_range,
    nsmul_eq_mul] at h ⊢
  norm_num at h ⊢
  linarith

theorem sum_residual_weights :
    ∑ j ∈ Ico 1 1000, position j * (1001-position j)/1001 ≤ 168000 := by
  let P (j : ℕ) : ℝ := (-(j : ℝ)^2 + 1000 * j + 2001/4)/1001
  have he : ∑ j ∈ Ico 1 1000, position j * (1001-position j)/1001 =
      ∑ j ∈ Ico 1 1000, P j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [position_internal hj]
    dsimp [P]
    ring
  rw [he]
  have h := split_first P
  dsimp [P] at h ⊢
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,
    sum_nat_real,sum_sq_real,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h ⊢
  norm_num at h ⊢
  linarith

theorem residual_norm_bound (f : ℕ → ℝ) :
    ∑ j ∈ Ico 1 1000, residual f j ^ 2 ≤ 168000 * energy (residual f) := by
  calc
    _ ≤ ∑ j ∈ Ico 1 1000,
      (position j * (1001-position j)/1001) * energy (residual f) :=
      Finset.sum_le_sum fun _ hj => zero_end_point_bound _ (residual_zero f) (residual_end f) hj
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right sum_residual_weights (energy_nonneg _)

theorem local_lin_bound (u v : ℝ) :
    ∑ j ∈ Ico 1 1000, lin u v j ^ 2 ≤ (999/2) * (u^2+v^2) := by
  let t (j : ℕ) := position j/1001
  have hterm j (hj : j ∈ Ico 1 1000) :
      lin u v j ^ 2 ≤ (1 - t j)*u^2 + t j*v^2 := by
    have hp := position_between hj
    have ht : 0 ≤ t j := div_nonneg hp.1.le (by norm_num)
    have hu : 0 ≤ 1 - t j := by dsimp [t]; linarith [hp.2]
    have hq := mul_nonneg (mul_nonneg ht hu) (sq_nonneg (u-v))
    have hx : lin u v j = (1-t j)*u + t j*v := by unfold lin; dsimp [t]; ring
    rw [hx]
    nlinarith only [hq]
  have h := Finset.sum_le_sum hterm
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib]
      change ((∑ i ∈ Ico 1 1000, (1 : ℝ)) - _) * u^2 + _ * v^2 = _
      have ht : ∑ i ∈ Ico 1 1000, t i = 999/2 := sum_position
      rw [ht, sum_const, Nat.card_Ico]
      norm_num
      ring

#print axioms energy_decomp
#print axioms residual_norm_bound
#print axioms local_lin_bound

end FixedDegree.Path
