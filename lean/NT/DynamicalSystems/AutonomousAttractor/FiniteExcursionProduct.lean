import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace AutonomousStrange.SeparatedExcursions

open scoped BigOperators
noncomputable section

/-- Count the imperfect steps, indexed from zero through n−1. -/
def badStepIndices (n : ℕ) (good : ℕ→Prop) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun k => ¬good k)

def badSteps (n : ℕ) (good : ℕ→Prop) : ℕ := (badStepIndices n good).card

theorem mem_badStepIndices (n : ℕ) (good : ℕ→Prop) (k : ℕ) :
    k∈badStepIndices n good ↔ k<n ∧ ¬good k := by
  classical
  rw [badStepIndices,Finset.mem_filter,Finset.mem_range]

theorem badSteps_and_le (n : ℕ) (g h : ℕ→Prop) :
    badSteps n (fun k => g k ∧ h k) ≤ badSteps n g+badSteps n h := by
  classical
  unfold badSteps
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le
    (badStepIndices n g) (badStepIndices n h))
  intro k hk
  obtain ⟨hk,hbad⟩ := (mem_badStepIndices n (fun k => g k ∧ h k) k).mp hk
  apply Finset.mem_union.mpr
  by_cases hg : g k
  · exact Or.inr ((mem_badStepIndices n h k).mpr ⟨hk,fun hh => hbad ⟨hg,hh⟩⟩)
  · exact Or.inl ((mem_badStepIndices n g k).mpr ⟨hk,hg⟩)

private theorem step_chain_mul_range {d fac : ℕ→ℝ} (hfac : ∀ i, 0 ≤ fac i) :
    ∀ n, (∀ i < n, d (i+1) ≤ fac i*d i) → d n ≤ (∏ i ∈ Finset.range n, fac i)*d 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have h' := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))
    calc
      _ ≤ fac n*d n := h n (Nat.lt_succ_self n)
      _ ≤ fac n*((∏ i ∈ Finset.range n, fac i)*d 0) := mul_le_mul_of_nonneg_left h' (hfac n)
      _ = _ := by rw [Finset.prod_range_succ]; ring

/-- Multipliers at most b⁻¹ on good steps and at most b⁴ on bad
steps give a net factor at most b⁻⌊n/2⌋ when at most a tenth of the
steps are bad. This uses the exact finite product. -/
theorem excursion_product_half_power (b : ℝ) (hb : 1 ≤ b) (n : ℕ)
    (good : ℕ→Prop) (d : ℕ→ℝ) (hd : 0 ≤ d 0)
    (hbad : 10*badSteps n good ≤ n)
    (hgood : ∀ i < n, good i → d (i+1) ≤ b⁻¹*d i)
    (hglob : ∀ i < n, d (i+1) ≤ b^4*d i) :
    d n ≤ (b⁻¹)^(n/2)*d 0 := by
  classical
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let fac (i : ℕ) := if good i then b⁻¹ else b^4
  let G := (Finset.range n).filter good
  let B := (Finset.range n).filter (fun k => ¬good k)
  have hB : B.card=badSteps n good := rfl
  have hcard : G.card+B.card=n := by
    simpa only [Finset.card_range,G,B] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range n) good)
  have hBg : 10*B.card ≤ n := by rw [hB]; exact hbad
  have hfac₀ (i : ℕ) : 0 ≤ fac i := by unfold fac; split <;> positivity
  have hfac (i : ℕ) (hi : i < n) : d (i+1) ≤ fac i*d i := by
    by_cases hg : good i
    · simpa only [fac,if_pos hg] using hgood i hi hg
    · simpa only [fac,if_neg hg] using hglob i hi
  have hprod : (∏ i ∈ Finset.range n, fac i)=(b⁻¹)^G.card*(b^4)^B.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) good fac]
    change (∏ i ∈ G, fac i)*(∏ i ∈ B, fac i)=_
    congr 1
    · calc
        _ = ∏ _i ∈ G, b⁻¹ := Finset.prod_congr rfl (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          simp only [fac,if_pos h])
        _ = _ := Finset.prod_const _
    · calc
        _ = ∏ _i ∈ B, b^4 := Finset.prod_congr rfl (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          simp only [fac,if_neg h])
        _ = _ := Finset.prod_const _
  have he : (b⁻¹)^G.card*(b^4)^B.card=(b⁻¹)^(G.card-4*B.card) := by
    conv_lhs => rw [show G.card=(G.card-4*B.card)+4*B.card by omega,pow_add]
    rw [mul_assoc,show (b⁻¹)^(4*B.card)*(b^4)^B.card=1 by
      rw [← pow_mul b,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hb₀.ne')],mul_one]
  have hinv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hbound : (b⁻¹)^(G.card-4*B.card) ≤ (b⁻¹)^(n/2) :=
    pow_le_pow_of_le_one (by positivity) hinv (by omega)
  refine (step_chain_mul_range hfac₀ n hfac).trans (mul_le_mul_of_nonneg_right ?_ hd)
  rw [hprod,he]
  exact hbound

#print axioms badSteps_and_le
#print axioms excursion_product_half_power

end
end AutonomousStrange.SeparatedExcursions
