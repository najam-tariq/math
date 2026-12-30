/- Frozen reference for family 026. Keep separate from the candidate import graph. -/
import NT.NetworkScience.DeletionOrdering.SampledLiteralGood

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

def negativeEligibleLimit (plus : Bool) : ℝ := if plus then 3/5 else 1/10

def positiveEligibleLimit (plus : Bool) : ℝ := if plus then 9/10 else 2/5

lemma sampled_negative_literal_good (plus : Bool) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ τ : DegreeSample n,
      sampledClassDistance τ < literalClassRadius n K →
      LiteralComparison (sampledNegativeLiteralCut τ plus)
        (fun v => (subcriticalRetention plus (τ v):ℝ)) (negativeEligibleLimit plus) B := by
  refine ⟨64000000*K^2,?_⟩
  have hN := evenVertices_card_diverges.eventually (eventually_ge_atTop (80000:ℝ))
  have hsmall := (tendsto_order.1 (literalClassRadius_tendsto K)).2 (1/1000000) (by norm_num)
  filter_upwards [hN,hsmall] with n hn hδ τ hNear
  cases plus
  · have hBelow : above (2:Type3)+3*(1/1000000) < (27:ℝ)/1780 := by
      norm_num [above,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    have hAbove : (27:ℝ)/1780+4*(1/1000000) < above (2:Type3)+vertex 2 := by
      norm_num [above,vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    exact targeted_literal_good τ 27 1780 (by decide) 2 K hK (1/10) (by
      norm_num [above,vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail])
      (by norm_num) (by norm_num) hn hδ.le hBelow hAbove hNear (subcriticalRetention false) (by
        intro j
        change (targeted targetMinusCut j:ℝ)=_
        rw [targeted_minus_values]
        fin_cases j
        · change (1:ℝ)=(if (0:Type3)=2 then 1/10 else if (0:Type3)<2 then 1 else 0)
          rw [if_neg (by decide : (0:Type3)≠2),if_pos (by decide : (0:Type3)<2)]
        · change (1:ℝ)=(if (1:Type3)=2 then 1/10 else if (1:Type3)<2 then 1 else 0)
          rw [if_neg (by decide : (1:Type3)≠2),if_pos (by decide : (1:Type3)<2)]
        · change (1/10:ℝ)=(if (2:Type3)=2 then 1/10 else if (2:Type3)<2 then 1 else 0)
          rw [if_pos rfl])
  · exact uniform_literal_good τ 2 5 (by decide) (by decide) K hK (3/5) (by norm_num)
      (by norm_num) (by norm_num) hn hδ.le (subcriticalRetention true) (fun _ => by
        norm_num [subcriticalRetention,uniform,randomPlusCut])

lemma sampled_positive_literal_good (plus : Bool) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ τ : DegreeSample n,
      sampledClassDistance τ < literalClassRadius n K →
      LiteralComparison (sampledPositiveLiteralCut τ plus)
        (fun v => (positiveRetention plus (τ v):ℝ)) (positiveEligibleLimit plus) B := by
  refine ⟨64000000*K^2,?_⟩
  have hN := evenVertices_card_diverges.eventually (eventually_ge_atTop (80000:ℝ))
  have hsmall := (tendsto_order.1 (literalClassRadius_tendsto K)).2 (1/1000000) (by norm_num)
  filter_upwards [hN,hsmall] with n hn hδ τ hNear
  cases plus
  · exact uniform_literal_good τ 3 5 (by decide) (by decide) K hK (2/5) (by norm_num)
      (by norm_num) (by norm_num) hn hδ.le (positiveRetention false) (fun _ => by
        norm_num [positiveRetention,uniform,randomMinusCut])
  · have hBelow : above (1:Type3)+3*(1/1000000) < (85:ℝ)/1780 := by norm_num [above]
    have hAbove : (85:ℝ)/1780+4*(1/1000000) < above (1:Type3)+vertex 1 := by norm_num [above,vertex]
    exact targeted_literal_good τ 85 1780 (by decide) 1 K hK (9/10) (by norm_num [above,vertex])
      (by norm_num) (by norm_num) hn hδ.le hBelow hAbove hNear (positiveRetention true) (by
        intro j
        change (targeted targetPlusCut j:ℝ)=_
        rw [targeted_plus_values]
        fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail])

lemma sampledGiantIndicator_mono {n : ℕ} (ε : ℝ) : Monotone (sampledGiantIndicator (n := n) ε) := by
  intro G H h
  unfold sampledGiantIndicator
  by_cases hg : FiniteGraph.hasLinearComponent G ε
  · obtain ⟨v,hv⟩ := hg
    have hh : FiniteGraph.hasLinearComponent H ε :=
      ⟨v,hv.trans (Nat.cast_le.mpr (component_card_le_of_le h v))⟩
    rw [if_pos ⟨v,hv⟩,if_pos hh]
  · rw [if_neg hg]
    split_ifs <;> norm_num

lemma sampledNoGiantIndicator_antitone {n : ℕ} (ε : ℝ) :
    Antitone (sampledNoGiantIndicator (n := n) ε) := by
  intro G H h
  have he (J : SimpleGraph (EvenVertices n)) : sampledNoGiantIndicator ε J=1-sampledGiantIndicator ε J := by
    unfold sampledNoGiantIndicator sampledGiantIndicator
    split_ifs <;> norm_num
  rw [he,he]
  exact sub_le_sub_left (sampledGiantIndicator_mono ε h) 1

lemma sampledNoGiantIndicator_bounds {n : ℕ} (ε : ℝ) (G : SimpleGraph (EvenVertices n)) :
    0 ≤ sampledNoGiantIndicator ε G ∧ sampledNoGiantIndicator ε G ≤ 1 := by
  unfold sampledNoGiantIndicator
  split_ifs <;> norm_num

theorem sampled_exact_subcritical_no_giant (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralMatchingTest plus τ (sampledNegativeLiteralCut τ plus) (sampledGiantIndicator ε)))
      atTop (𝓝 0) := by
  have hq₀ : 0 < negativeEligibleLimit plus := by cases plus <;> norm_num [negativeEligibleLimit]
  have hq₁ : negativeEligibleLimit plus < 1 := by cases plus <;> norm_num [negativeEligibleLimit]
  exact sampled_literal_transfer plus (fun _ τ => sampledNegativeLiteralCut τ plus)
    (subcriticalRetention plus) (negativeEligibleLimit plus) hq₀ hq₁ (fun _ => sampledGiantIndicator ε)
    (fun _ => sampledGiantIndicator_nonneg ε) (fun _ => sampledGiantIndicator_le_one ε)
    (fun _ => Or.inl (sampledGiantIndicator_mono ε)) (sampled_negative_literal_good plus)
    (sampled_subcritical_no_giant plus ε hε)

theorem sampled_exact_supercritical_giant (plus : Bool) :
    ∃ ε>0, Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralMatchingTest plus τ (sampledPositiveLiteralCut τ plus) (sampledNoGiantIndicator ε)))
      atTop (𝓝 0) := by
  obtain ⟨ε,hε,h⟩ := sampled_supercritical_giant plus
  have hq₀ : 0 < positiveEligibleLimit plus := by cases plus <;> norm_num [positiveEligibleLimit]
  have hq₁ : positiveEligibleLimit plus < 1 := by cases plus <;> norm_num [positiveEligibleLimit]
  exact ⟨ε,hε,sampled_literal_transfer plus (fun _ τ => sampledPositiveLiteralCut τ plus)
    (positiveRetention plus) (positiveEligibleLimit plus) hq₀ hq₁ (fun _ => sampledNoGiantIndicator ε)
    (fun _ G => (sampledNoGiantIndicator_bounds ε G).1) (fun _ G => (sampledNoGiantIndicator_bounds ε G).2)
    (fun _ => Or.inr (sampledNoGiantIndicator_antitone ε)) (sampled_positive_literal_good plus) h⟩

theorem sampled_literal_simple_transfer (plus : Bool) (D : ∀ n,DegreeSample n → LiteralCut (EvenVertices n))
    (f : ∀ n,SimpleGraph (EvenVertices n)→ℝ) (hf : ∀ n G,0 ≤ f n G)
    (h : Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralMatchingTest plus τ (D n τ) (f n))) atTop (𝓝 0)) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralDirectTest plus τ (D n τ) (f n))) atTop (𝓝 0) := by
  have hh := sampledSimple_transfer plus (fun n τ p =>
    (D n τ).mean (fun χ => f n (sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ)))
    (fun n τ _ => (D n τ).mean_nonneg _ (fun _ => hf n _)) h
  have he (n : ℕ) (τ : DegreeSample n) :
      sampledSimpleMatchingTest plus τ (fun p =>
        (D n τ).mean (fun χ => f n (sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ))) =
      sampledLiteralDirectTest plus τ (D n τ) (f n) :=
    sampledSimpleMatchingTest_eq_direct plus τ (fun G => (D n τ).mean (fun χ => f n (sampledSiteGraph G χ)))
  simpa only [he] using hh

/-- Newman's four phase comparisons with independently sampled
initial degrees and exactly the source fraction of vertices removed
(rounding down to an integer). Both sampling laws use the original
degree priority and uniform tie choices. -/
theorem sampled_exact_reversal :
    (∀ n (τ : DegreeSample n) plus,
      (sampledNegativeLiteralCut τ plus).removed=sampledNegativeRemoved plus (Fintype.card (EvenVertices n))) ∧
    (∀ n (τ : DegreeSample n) plus,
      (sampledPositiveLiteralCut τ plus).removed=sampledPositiveRemoved plus (Fintype.card (EvenVertices n))) ∧
    (∀ plus ε,0<ε → Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralMatchingTest plus τ (sampledNegativeLiteralCut τ plus) (sampledGiantIndicator ε))) atTop (𝓝 0)) ∧
    (∀ plus,∃ ε>0,Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralMatchingTest plus τ (sampledPositiveLiteralCut τ plus) (sampledNoGiantIndicator ε))) atTop (𝓝 0)) ∧
    (∀ plus ε,0<ε → Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralDirectTest plus τ (sampledNegativeLiteralCut τ plus) (sampledGiantIndicator ε))) atTop (𝓝 0)) ∧
    (∀ plus,∃ ε>0,Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralDirectTest plus τ (sampledPositiveLiteralCut τ plus) (sampledNoGiantIndicator ε))) atTop (𝓝 0)) := by
  refine ⟨fun _ => sampledNegativeLiteralCut_removed,fun _ => sampledPositiveLiteralCut_removed,
    sampled_exact_subcritical_no_giant,sampled_exact_supercritical_giant,?_,?_⟩
  · intro plus ε hε
    exact sampled_literal_simple_transfer plus (fun _ τ => sampledNegativeLiteralCut τ plus)
      (fun _ => sampledGiantIndicator ε) (fun _ => sampledGiantIndicator_nonneg ε)
      (sampled_exact_subcritical_no_giant plus ε hε)
  · intro plus
    obtain ⟨ε,hε,h⟩ := sampled_exact_supercritical_giant plus
    exact ⟨ε,hε,sampled_literal_simple_transfer plus (fun _ τ => sampledPositiveLiteralCut τ plus)
      (fun _ => sampledNoGiantIndicator ε) (fun _ G => (sampledNoGiantIndicator_bounds ε G).1) h⟩

#print axioms sampled_exact_reversal

end Pairing
end
end Newman
