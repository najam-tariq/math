import NT.NetworkScience.DeletionOrdering.SampledLiteralCoupling

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section

namespace Retention

variable {A : Type*} [Fintype A] [DecidableEq A]

lemma iidWeight_pos {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (χ : A→Bool) :
    0 < weight (fun _ : A => q) ∅ χ := by
  unfold weight
  apply Finset.prod_pos
  intro a _
  unfold factor
  simp only [Finset.notMem_empty,if_false]
  split_ifs
  · exact h₀
  · exact sub_pos.mpr h₁

/-- The exact second moment of one Bernoulli product likelihood ratio
in the other law. It depends on the population only through its size. -/
theorem iid_likelihood_second (p q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (∑ χ : A→Bool, (weight (fun _ : A => p) ∅ χ)^2 / weight (fun _ : A => q) ∅ χ) =
      (1+(p-q)^2/(q*(1-q)))^(Fintype.card A) := by
  let g (b : Bool) : ℝ := (if b then p^2 else (1-p)^2)/(if b then q else 1-q)
  have he (χ : A→Bool) : (weight (fun _ : A => p) ∅ χ)^2 / weight (fun _ : A => q) ∅ χ =
      ∏ a, g (χ a) := by
    unfold weight
    rw [← Finset.prod_pow,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro a _
    cases χ a <;> simp [factor,g]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : A => g),Finset.prod_const,Fintype.sum_bool]
  have h : g true+g false=1+(p-q)^2/(q*(1-q)) := by
    change p^2/q+(1-p)^2/(1-q)=1+(p-q)^2/(q*(1-q))
    field_simp [hq₀.ne', (sub_pos.mpr hq₁).ne']
    <;> ring
  rw [h,Finset.card_univ]

lemma iid_likelihood_second_le (p q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (∑ χ : A→Bool, (weight (fun _ : A => p) ∅ χ)^2 / weight (fun _ : A => q) ∅ χ) ≤ Real.exp ((Fintype.card A:ℝ)*((p-q)^2/(q*(1-q)))) := by
  rw [iid_likelihood_second p q hq₀ hq₁]
  let x := (p-q)^2/(q*(1-q))
  have hx : 0 ≤ x := div_nonneg (sq_nonneg _) (mul_nonneg hq₀.le (sub_nonneg.mpr hq₁.le))
  change (1+x)^Fintype.card A ≤ Real.exp ((Fintype.card A:ℝ)*x)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp x) _

/-- A bounded likelihood second moment transfers vanishing failure
probabilities. The cutoff parameter makes the transfer quantitative
without needing a lower bound on the failure probability. -/
theorem iid_average_change (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (T : ℝ) (hT : 0 < T) (f : (A→Bool)→ℝ) (hf₀ : ∀ χ,0 ≤ f χ) (hf₁ : ∀ χ,f χ ≤ 1) :
    average (fun _ => p) ∅ f ≤ T*average (fun _ => q) ∅ f +
      Real.exp ((Fintype.card A:ℝ)*((p-q)^2/(q*(1-q))))/T := by
  let P := weight (fun _ : A => p) ∅
  let Q := weight (fun _ : A => q) ∅
  have hf (χ : A→Bool) : P χ*f χ ≤ T*(Q χ*f χ)+(P χ)^2/(Q χ)/T := by
    have hP : 0 ≤ P χ := weight_nonneg _ _ _ (fun _ => hp₀) (fun _ => hp₁)
    have hQ : 0 < Q χ := iidWeight_pos hq₀ hq₁ χ
    by_cases h : P χ ≤ T*Q χ
    · have hle := mul_le_mul_of_nonneg_right h (hf₀ χ)
      have hn : 0 ≤ (P χ)^2/Q χ/T := by positivity
      rw [mul_assoc] at hle
      exact hle.trans (le_add_of_nonneg_right hn)
    · have hle : P χ ≤ (P χ)^2/Q χ/T := by
        rw [div_div,le_div_iff₀ (mul_pos hQ hT)]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using (le_of_lt (lt_of_not_ge h))) hP
      exact ((mul_le_mul_of_nonneg_left (hf₁ χ) hP).trans_eq (mul_one _)).trans
        (hle.trans (le_add_of_nonneg_left (mul_nonneg hT.le (mul_nonneg hQ.le (hf₀ χ)))))
  calc
    _ ≤ (∑ χ, (T*(Q χ*f χ)+(P χ)^2/Q χ/T)) := Finset.sum_le_sum fun χ _ => hf χ
    _ = T*average (fun _ => q) ∅ f + (∑ χ, (P χ)^2/Q χ)/T := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,average,Q]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right (iid_likelihood_second_le p q hq₀ hq₁) hT.le) _

#print axioms iid_likelihood_second
#print axioms iid_average_change
end Retention

namespace Pairing

open Retention SubsetSample

def LiteralCut.comparisonRates {V : Type} (D : LiteralCut V) (q : ℝ) (v : V) : ℝ :=
  Sum.elim (fun _ => q) (deterministicRate D.outside) (D.equiv.symm v)

lemma LiteralCut.comparisonRates_eligible {V : Type} (D : LiteralCut V) (q : ℝ) (a : D.Eligible) :
    D.comparisonRates q (D.equiv (Sum.inl a))=q := by simp [LiteralCut.comparisonRates]

lemma LiteralCut.comparisonRates_outside {V : Type} (D : LiteralCut V) (q : ℝ) (b : D.Outside) :
    D.comparisonRates q (D.equiv (Sum.inr b))=deterministicRate D.outside b := by simp [LiteralCut.comparisonRates]

/-- Compare a monotone exact-count cut to a fixed-rate independent
cut on the same eligible class. The cost of the rate error is
controlled by its square times the number of eligible vertices. -/
theorem LiteralCut.mean_le_comparison {V : Type} [Fintype V] [DecidableEq V] (D : LiteralCut V)
    (hv : 1 ≤ (Fintype.card D.Eligible:ℝ)*(D.eligibleRate*(1-D.eligibleRate)))
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (T : ℝ) (hT : 0 < T)
    (f : (V→Bool)→ℝ) (hf₀ : ∀ χ,0 ≤ f χ) (hf₁ : ∀ χ,f χ ≤ 1)
    (hmono : (∀ χ ψ, (∀ v, χ v → ψ v) → f χ ≤ f ψ) ∨
      (∀ χ ψ, (∀ v, χ v → ψ v) → f ψ ≤ f χ)) :
    D.mean f ≤ 512*(T*Retention.average (D.comparisonRates q) ∅ f+
      Real.exp ((Fintype.card D.Eligible:ℝ)*((D.eligibleRate-q)^2/(q*(1-q))))/T) := by
  refine (D.mean_le_product hv f hf₀ hmono).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [average_fixed_outside D.equiv _ _ D.outside D.productRates_eligible D.productRates_outside,
    average_fixed_outside D.equiv _ q D.outside (D.comparisonRates_eligible q) (D.comparisonRates_outside q)]
  exact iid_average_change D.eligibleRate q D.eligibleRate_bounds.1 D.eligibleRate_bounds.2 hq₀ hq₁ T hT
    (fun χ => f (liftFlags D.equiv D.outside χ)) (fun _ => hf₀ _) (fun _ => hf₁ _)

#print axioms LiteralCut.mean_le_comparison

end Pairing
end
end Newman
