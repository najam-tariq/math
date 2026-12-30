import NT.NetworkScience.DeletionOrdering.SampledLiteralTransfer

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

lemma vertex_lower (i : Type3) : (1/100:ℝ) ≤ vertex i := by
  fin_cases i <;> norm_num [vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma LiteralCut.card_eligible_le {V : Type} [Fintype V] (D : LiteralCut V) :
    Fintype.card D.Eligible ≤ Fintype.card V :=
  Fintype.card_le_of_injective (fun a => D.equiv (Sum.inl a))
    (fun _ _ h => Sum.inl.inj (D.equiv.injective h))

lemma literalRadius_sq (n : ℕ) (K : ℝ) :
    (Fintype.card (EvenVertices n):ℝ)*(literalClassRadius n K)^2=K^2 := by
  have hp : 0 < Fintype.card (EvenVertices n) := by rw [Fintype.card_fin]; positivity
  unfold literalClassRadius
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

/-- A rate error of order square-root scale produces a constant
likelihood exponent and eventually satisfies the finite variance condition. -/
theorem literal_comparison_good {n : ℕ} (D : LiteralCut (EvenVertices n))
    (s : EvenVertices n→ℝ) (K q : ℝ) (hK : 0 < K) (h₀ : (1/10:ℝ) ≤ q) (h₁ : q ≤ 9/10)
    (hN : (80000:ℝ) ≤ Fintype.card (EvenVertices n))
    (hsmall : literalClassRadius n K ≤ 1/1000000)
    (hcard : (Fintype.card (EvenVertices n):ℝ)/200 ≤ Fintype.card D.Eligible)
    (herr : |D.eligibleRate-q| ≤ 800*literalClassRadius n K)
    (hs : D.comparisonRates q=s) :
    LiteralComparison D s q (64000000*K^2) := by
  let N : ℝ := Fintype.card (EvenVertices n)
  let m : ℝ := Fintype.card D.Eligible
  let p := D.eligibleRate
  let δ := literalClassRadius n K
  have hδ : 0 < δ := literalClassRadius_pos n hK
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hm₀ : 0 ≤ m := Nat.cast_nonneg _
  have hm : m ≤ N := by
    change (Fintype.card D.Eligible:ℝ)≤(Fintype.card (EvenVertices n):ℝ)
    exact_mod_cast D.card_eligible_le
  have hP₀ : (1/20:ℝ) ≤ p := by linarith only [(abs_le.mp herr).1,hsmall,h₀]
  have hP₁ : (1/20:ℝ) ≤ 1-p := by linarith only [(abs_le.mp herr).2,hsmall,h₁]
  have hm₁ : 400 ≤ m := by linarith only [hN,hcard]
  have hpVar : (1/400:ℝ) ≤ p*(1-p) := by
    have h := mul_le_mul hP₀ hP₁ (by norm_num) (by linarith only [hP₀])
    norm_num at h ⊢
    exact h
  have hqVar : (1/100:ℝ) ≤ q*(1-q) := by
    have h := mul_le_mul h₀ (show (1/10:ℝ) ≤ 1-q by linarith only [h₁])
      (by norm_num) (by linarith only [h₀])
    norm_num at h ⊢
    exact h
  have hQ : 0 < q*(1-q) := lt_of_lt_of_le (by norm_num) hqVar
  have hPow : (p-q)^2 ≤ (800*δ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) herr 2
  have hscale : N*δ^2=K^2 := literalRadius_sq n K
  refine ⟨?_,hs,?_⟩
  · change (1:ℝ) ≤ m*(p*(1-p))
    have h := mul_le_mul hm₁ hpVar (by norm_num) hm₀
    norm_num at h ⊢
    exact h
  · change m*((p-q)^2/(q*(1-q))) ≤ 64000000*K^2
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hQ).mpr
    calc
      _ ≤ m*(800*δ)^2 := mul_le_mul_of_nonneg_left hPow hm₀
      _ ≤ N*(800*δ)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = 640000*K^2 := by
        calc
          _ = 640000*(N*δ^2) := by ring
          _ = _ := by rw [hscale]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hqVar (show 0 ≤ (64000000:ℝ)*K^2 by positivity)
        nlinarith only [h]

theorem uniform_literal_good {n : ℕ} (τ : DegreeSample n) (a b : ℕ) (hab : a ≤ b) (hb : 0 < b)
    (K : ℝ) (hK : 1 ≤ K) (q : ℝ) (hq : q=1-(a:ℝ)/b)
    (h₀ : (1/10:ℝ) ≤ q) (h₁ : q ≤ 9/10) (hN : (80000:ℝ) ≤ Fintype.card (EvenVertices n))
    (hsmall : literalClassRadius n K ≤ 1/1000000) (s : Type3→Chance)
    (hs : ∀ i,(s i:ℝ)=q) :
    LiteralComparison (literalUniformCut (EvenVertices n) (a*Fintype.card (EvenVertices n)/b))
      (fun v => (s (τ v):ℝ)) q (64000000*K^2) := by
  let D := literalUniformCut (EvenVertices n) (a*Fintype.card (EvenVertices n)/b)
  have hN₀ : 0 < Fintype.card (EvenVertices n) := by rw [Fintype.card_fin]; positivity
  have hδ : 0 < literalClassRadius n K := literalClassRadius_pos n (zero_lt_one.trans_le hK)
  have he := literalUniform_rate_error (V := EvenVertices n) hN₀ a b hab hb
  rw [← hq] at he
  refine literal_comparison_good D _ K q (zero_lt_one.trans_le hK) h₀ h₁ hN hsmall ?_ ?_ ?_
  · change (Fintype.card (EvenVertices n):ℝ)/200 ≤ Fintype.card (EvenVertices n)
    linarith only [hN]
  · refine he.trans ((literalClassRadius_not_smaller_than_rounding n hK).trans ?_)
    linarith only [hδ]
  · funext v
    rw [hs]
    have hEq : D.equiv (Sum.inl v)=v := rfl
    calc
      _ = D.comparisonRates q (D.equiv (Sum.inl v)) := congrArg (D.comparisonRates q) hEq.symm
      _ = _ := D.comparisonRates_eligible q v

theorem targeted_literal_good {n : ℕ} (τ : DegreeSample n) (a b : ℕ) (hb : 0 < b)
    (i : Type3) (K : ℝ) (hK : 1 ≤ K) (q : ℝ) (hq : q=(above i+vertex i-(a:ℝ)/b)/vertex i)
    (h₀ : (1/10:ℝ) ≤ q) (h₁ : q ≤ 9/10) (hN : (80000:ℝ) ≤ Fintype.card (EvenVertices n))
    (hsmall : literalClassRadius n K ≤ 1/1000000)
    (hBelow : above i+3*(1/1000000) < (a:ℝ)/b)
    (hAbove : (a:ℝ)/b+4*(1/1000000) < above i+vertex i)
    (hNear : sampledClassDistance τ < literalClassRadius n K) (s : Type3→Chance)
    (hs : ∀ j,(s j:ℝ)=if j=i then q else if j < i then 1 else 0) :
    LiteralComparison (literalTargetedCut τ (a*Fintype.card (EvenVertices n)/b))
      (fun v => (s (τ v):ℝ)) q (64000000*K^2) := by
  let N := Fintype.card (EvenVertices n)
  let r := a*N/b
  let δ := literalClassRadius n K
  let D := literalTargetedCut τ r
  have hN₀ : 0 < N := by dsimp [N]; rw [Fintype.card_fin]; positivity
  have hδ : 0 < δ := literalClassRadius_pos n (zero_lt_one.trans_le hK)
  have hi₀ : above i+3*δ < (a:ℝ)/b := by linarith only [hsmall,hBelow]
  have hi₁ : (a:ℝ)/b+4*δ < above i+vertex i := by linarith only [hsmall,hAbove]
  have hi₂ : δ ≤ vertex i/2 := by linarith only [hsmall,vertex_lower i]
  have hclass (j : Type3) : |sampledClassFraction τ j-vertex j| ≤ δ :=
    (by simpa only [Real.norm_eq_abs,Pi.sub_apply,sampledClassDistance] using
      norm_le_pi_norm (sampledClassFraction τ-vertex) j : _ ≤ sampledClassDistance τ).trans hNear.le
  have hR := (integer_removal_fraction_error N a b hN₀ hb).trans (literalClassRadius_not_smaller_than_rounding n hK)
  obtain ⟨he,hcard,herr⟩ := literalTargeted_rate_error τ hN₀ r ((a:ℝ)/b) i hδ hclass hR hi₀ hi₁ hi₂
  refine literal_comparison_good D _ K q (zero_lt_one.trans_le hK) h₀ h₁ hN hsmall ?_ ?_ ?_
  · refine (le_trans ?_ hcard)
    change (N:ℝ)/200≤vertex i/2*(N:ℝ)
    have hh : (1/200:ℝ)≤vertex i/2 := by linarith [vertex_lower i]
    calc
      _ = (1/200:ℝ)*(N:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)
  · rw [hq]
    refine herr.trans ?_
    apply (div_le_iff₀ (vertex_pos i)).mpr
    have h := mul_le_mul_of_nonneg_left (vertex_lower i) (show 0 ≤ 800*δ by positivity)
    linarith only [h]
  · funext v
    rw [hs]
    change (literalTargetedCut τ r).comparisonRates q v=_
    rw [literalTargetedCut,he]
    let Y := literalTargetedCutAt τ r i
    by_cases hv : τ v=i
    · let w : Y.Eligible := ⟨v,hv⟩
      have hw : Y.equiv (Sum.inl w)=v := rfl
      calc
        _ = Y.comparisonRates q (Y.equiv (Sum.inl w)) := congrArg (Y.comparisonRates q) hw.symm
        _ = q := Y.comparisonRates_eligible q w
        _ = _ := by rw [if_pos hv]
    · let w : Y.Outside := ⟨v,hv⟩
      have hw : Y.equiv (Sum.inr w)=v := rfl
      calc
        _ = Y.comparisonRates q (Y.equiv (Sum.inr w)) := congrArg (Y.comparisonRates q) hw.symm
        _ = Retention.deterministicRate Y.outside w := Y.comparisonRates_outside q w
        _ = _ := by rw [if_neg hv]; simp [Y,w,literalTargetedCutAt,Retention.deterministicRate]

#print axioms literal_comparison_good
#print axioms targeted_literal_good

end Pairing
end
end Newman
