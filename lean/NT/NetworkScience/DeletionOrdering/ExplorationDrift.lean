import Mathlib

open Finset
open scoped BigOperators

namespace Newman
noncomputable section

namespace Exploration

/-- A finite-branch adaptive process. Branch weights are probabilities
at the current state. Rewards are increments accumulated along the
observed branches. -/
structure Process (S B : Type*) [Fintype B] where
  weight : S→B→ℝ
  weight_nonneg : ∀ s b, 0 ≤ weight s b
  weight_sum : ∀ s, ∑ b, weight s b=1
  next : S→B→S
  reward : S→B→ℝ

namespace Process

variable {S B : Type*} [Fintype B] (P : Process S B)

def eval : ℕ→S→(ℝ→ℝ)→ℝ
  | 0, _, f => f 0
  | t+1, s, f => ∑ b, P.weight s b * eval t (P.next s b) (fun r => f (P.reward s b+r))

lemma eval_le (t : ℕ) (s : S) (f g : ℝ→ℝ) (h : ∀ r, f r ≤ g r) :
    P.eval t s f ≤ P.eval t s g := by
  induction t generalizing s f g with
  | zero => exact h 0
  | succ t ih =>
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (ih _ _ _ (fun r => h (P.reward s b+r))) (P.weight_nonneg s b)

lemma eval_mul (t : ℕ) (s : S) (c : ℝ) (f : ℝ→ℝ) :
    P.eval t s (fun x => c*f x)=c*P.eval t s f := by
  induction t generalizing s f with
  | zero => rfl
  | succ t ih =>
    simp only [eval,ih,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma eval_const (t : ℕ) (s : S) (c : ℝ) :
    P.eval t s (fun _ => c)=c := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [eval,ih,← Finset.sum_mul,P.weight_sum,one_mul]

/-- Taylor with an explicit quadratic remainder, applied to the reward
distribution at one state. For positive drift and sufficiently small
tilt, the negative exponential contracts at each query. -/
lemma one_step_negative_exp (s : S) (μ L θ : ℝ)
    (hμ : 0<μ) (hL : 0<L) (hθ : 0 ≤ θ)
    (hsmall : θ*L ≤ 1) (hsmall₂ : θ*L^2 ≤ μ/2)
    (hb : ∀ b, |P.reward s b| ≤ L)
    (hdrift : μ ≤ ∑ b, P.weight s b*P.reward s b) :
    (∑ b, P.weight s b*Real.exp (-θ*P.reward s b)) ≤ Real.exp (-θ*μ/2) := by
  have ht (b : B) : Real.exp (-θ*P.reward s b) ≤ 1-θ*P.reward s b+(θ*L)^2 := by
    have hball : |-θ*P.reward s b| ≤ θ*L := by
      rw [abs_mul,abs_neg,abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left (hb b) hθ
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hball.trans hsmall))).2
    have hh' := pow_le_pow_left₀ (abs_nonneg (-θ*P.reward s b)) hball 2
    rw [sq_abs] at hh'
    linarith only [hh,hh']
  calc
    _ ≤ ∑ b, P.weight s b*(1-θ*P.reward s b+(θ*L)^2) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (ht b) (P.weight_nonneg s b))
    _ = 1-θ*(∑ b, P.weight s b*P.reward s b)+(θ*L)^2 := by
      simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [← Finset.sum_mul,P.weight_sum,one_mul]
      have hh : (∑ b, P.weight s b*(θ*P.reward s b)) =
          θ*(∑ b, P.weight s b*P.reward s b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hh]
    _ ≤ 1+(-θ*μ/2) := by
      have h₁ := mul_le_mul_of_nonneg_left hdrift hθ
      have h₂ := mul_le_mul_of_nonneg_left hsmall₂ hθ
      nlinarith only [h₁,h₂]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (-θ*μ/2)

/-- The negative exponential bound compounds through an adaptive
finite history whenever each reachable state satisfies the drift and
boundedness hypotheses. -/
theorem eval_negative_exp (good : ℕ→S→Prop) (μ L θ : ℝ)
    (hμ : 0<μ) (hL : 0<L) (hθ : 0 ≤ θ)
    (hsmall : θ*L ≤ 1) (hsmall₂ : θ*L^2 ≤ μ/2)
    (hbound : ∀ t s, good (t+1) s → ∀ b, |P.reward s b| ≤ L)
    (hdrift : ∀ t s, good (t+1) s → μ ≤ ∑ b, P.weight s b*P.reward s b)
    (hnext : ∀ t s, good (t+1) s → ∀ b, 0 < P.weight s b → good t (P.next s b)) :
    ∀ t s, good t s →
      P.eval t s (fun r => Real.exp (-θ*r)) ≤ (Real.exp (-θ*μ/2))^t := by
  intro t
  induction t with
  | zero => intro s _; simp [eval]
  | succ t ih =>
    intro s hs
    simp only [eval]
    have he (b : B) : (fun r => Real.exp (-θ*(P.reward s b+r))) =
        (fun r => Real.exp (-θ*P.reward s b)*Real.exp (-θ*r)) := by
      funext r
      rw [mul_add,Real.exp_add]
    simp_rw [he,P.eval_mul]
    calc
      _ ≤ ∑ b, P.weight s b*(Real.exp (-θ*P.reward s b)*(Real.exp (-θ*μ/2))^t) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases hb : P.weight s b=0
        · simp [hb]
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (ih _ (hnext t s hs b (lt_of_le_of_ne (P.weight_nonneg s b) (Ne.symm hb)))) (Real.exp_pos _).le)
            (P.weight_nonneg _ _)
      _ = (∑ b, P.weight s b*Real.exp (-θ*P.reward s b))*(Real.exp (-θ*μ/2))^t := by
        simp only [Finset.sum_mul,mul_assoc]
      _ ≤ _ := by
        rw [pow_succ,mul_comm ((Real.exp (-θ*μ/2))^t) (Real.exp (-θ*μ/2))]
        exact mul_le_mul_of_nonneg_right
          (P.one_step_negative_exp s μ L θ hμ hL hθ hsmall hsmall₂ (hbound t s hs) (hdrift t s hs))
          (pow_nonneg (Real.exp_pos _).le _)

/-- With per-query drift μ, falling below μ/4 per query has an
exponentially small upper bound. -/
theorem lower_tail (good : ℕ→S→Prop) (μ L θ : ℝ)
    (hμ : 0<μ) (hL : 0<L) (hθ : 0<θ)
    (hsmall : θ*L ≤ 1) (hsmall₂ : θ*L^2 ≤ μ/2)
    (hbound : ∀ t s, good (t+1) s → ∀ b, |P.reward s b| ≤ L)
    (hdrift : ∀ t s, good (t+1) s → μ ≤ ∑ b, P.weight s b*P.reward s b)
    (hnext : ∀ t s, good (t+1) s → ∀ b, 0 < P.weight s b → good t (P.next s b))
    (t : ℕ) (s : S) (hs : good t s) :
    P.eval t s (fun r => if r ≤ μ*(t:ℝ)/4 then 1 else 0) ≤ Real.exp (-θ*μ*(t:ℝ)/4) := by
  let cutoff := μ*(t:ℝ)/4
  have hf (r : ℝ) : (if r ≤ cutoff then (1:ℝ) else 0) ≤ Real.exp (θ*cutoff)*Real.exp (-θ*r) := by
    rw [← Real.exp_add]
    split_ifs with hr
    · have hh : 0 ≤ θ*cutoff+-θ*r := by
        have hh := mul_le_mul_of_nonneg_left hr hθ.le
        linarith
      simpa using Real.exp_le_exp.mpr hh
    · exact (Real.exp_pos _).le
  refine (P.eval_le t s _ _ hf).trans ?_
  rw [P.eval_mul]
  calc
    _ ≤ Real.exp (θ*cutoff)*(Real.exp (-θ*μ/2))^t :=
      mul_le_mul_of_nonneg_left
        (P.eval_negative_exp good μ L θ hμ hL hθ.le hsmall hsmall₂ hbound hdrift hnext t s hs)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; dsimp [cutoff]; ring

#print axioms lower_tail

end Process
end Exploration
end
end Newman
