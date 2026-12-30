import Mathlib

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Retention

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent Bernoulli retention at every unfixed vertex. Members
of the fixed set are deterministically live. -/
def factor (s : V→ℝ) (fixed : Finset V) (v : V) (b : Bool) : ℝ :=
  if v ∈ fixed then (if b then 1 else 0) else (if b then s v else 1-s v)

def weight (s : V→ℝ) (fixed : Finset V) (χ : V→Bool) : ℝ :=
  ∏ v, factor s fixed v (χ v)

lemma factor_sum (s : V→ℝ) (fixed : Finset V) (v : V) :
    ∑ b : Bool, factor s fixed v b = 1 := by
  by_cases hv : v ∈ fixed <;> simp [Fintype.sum_bool,factor,hv]

lemma weight_sum (s : V→ℝ) (fixed : Finset V) : ∑ χ : V→Bool, weight s fixed χ = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun v _ => factor_sum s fixed v)

lemma weight_nonneg (s : V→ℝ) (fixed : Finset V) (χ : V→Bool)
    (hs₀ : ∀ v, 0 ≤ s v) (hs₁ : ∀ v, s v ≤ 1) : 0 ≤ weight s fixed χ := by
  apply Finset.prod_nonneg
  intro v _
  unfold factor
  split_ifs <;> first | positivity | exact hs₀ _ | exact sub_nonneg.mpr (hs₁ _)

lemma weight_fresh_coin (s : V→ℝ) (fixed : Finset V) (χ : V→Bool) {w : V}
    (hw : w ∉ fixed) :
    weight s fixed χ*(if χ w then 1 else 0) = s w*weight s (insert w fixed) χ := by
  have he (v : V) (hv : v ∈ Finset.univ.erase w) :
      factor s fixed v (χ v)=factor s (insert w fixed) v (χ v) := by
    simp only [factor,Finset.mem_insert,(Finset.mem_erase.mp hv).1,false_or]
  have hp := Finset.prod_congr (s₁ := Finset.univ.erase w) rfl he
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ (fun v => factor s fixed v (χ v)) (Finset.mem_univ w),
    ← Finset.mul_prod_erase Finset.univ (fun v => factor s (insert w fixed) v (χ v)) (Finset.mem_univ w),hp]
  by_cases hb : χ w <;> simp [factor,hw,hb]

/-- Reading a fresh retained vertex contributes exactly its probability
and fixes it to live in the remaining product. -/
theorem expectation_fresh_coin (s : V→ℝ) (fixed : Finset V) {w : V}
    (hw : w ∉ fixed) (f : (V→Bool)→ℝ) :
    (∑ χ : V→Bool, weight s fixed χ*(if χ w then f χ else 0)) =
      s w*(∑ χ : V→Bool, weight s (insert w fixed) χ*f χ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  calc
    _ = (weight s fixed χ*(if χ w then 1 else 0))*f χ := by
      by_cases h : χ w <;> simp [h]
    _ = _ := by rw [weight_fresh_coin s fixed χ hw,mul_assoc]

#print axioms weight_sum
#print axioms expectation_fresh_coin

end Retention
end
end Newman
