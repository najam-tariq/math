import NT.NetworkScience.DeletionOrdering.SampledLiteralEstimates

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match Retention SubsetSample

def sampledIndependentTest {n : ℕ} (plus : Bool) (τ : DegreeSample n) (s : EvenVertices n→ℝ)
    (f : SimpleGraph (EvenVertices n)→ℝ) : ℝ :=
  sampledMatchingTest plus τ (fun p => Retention.average s ∅ (fun χ =>
    f (sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ)))

lemma sampledMatchingTest_mono {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    {f g : Bare (SampledStubs τ)→ℝ} (h : ∀ p,f p ≤ g p) :
    sampledMatchingTest plus τ f ≤ sampledMatchingTest plus τ g := by
  unfold sampledMatchingTest
  apply div_le_div_of_nonneg_right _ (sampledPartition_pos plus τ).le
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p)
    (Finset.prod_nonneg fun a _ => endpoint_nonneg plus _ _)

lemma sampledMatchingTest_const {n : ℕ} (plus : Bool) (τ : DegreeSample n) (c : ℝ) :
    sampledMatchingTest plus τ (fun _ => c)=c := by
  unfold sampledMatchingTest
  rw [← Finset.sum_mul]
  change sampledPartition plus τ*c/sampledPartition plus τ=c
  rw [mul_comm (sampledPartition plus τ),mul_div_cancel_right₀ _ (sampledPartition_pos plus τ).ne']

lemma sampledMatchingTest_add {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f g : Bare (SampledStubs τ)→ℝ) :
    sampledMatchingTest plus τ (fun p => f p+g p)=sampledMatchingTest plus τ f+sampledMatchingTest plus τ g := by
  simp only [sampledMatchingTest,mul_add,Finset.sum_add_distrib,add_div]

lemma sampledMatchingTest_mul {n : ℕ} (plus : Bool) (τ : DegreeSample n) (c : ℝ)
    (f : Bare (SampledStubs τ)→ℝ) :
    sampledMatchingTest plus τ (fun p => c*f p)=c*sampledMatchingTest plus τ f := by
  simp only [sampledMatchingTest,mul_left_comm _ c,←Finset.mul_sum,mul_div_assoc]

lemma LiteralCut.mean_nonneg {V : Type} (D : LiteralCut V) (f : (V→Bool)→ℝ)
    (hf : ∀ χ,0 ≤ f χ) : 0 ≤ D.mean f :=
  fixedSizeMean_nonneg (fun S => hf _)

lemma LiteralCut.mean_le_one {V : Type} (D : LiteralCut V) (f : (V→Bool)→ℝ)
    (hf : ∀ χ,f χ ≤ 1) : D.mean f ≤ 1 := by
  letI : Nonempty (Sized D.Eligible D.kept) := sized_nonempty ⟨D.kept,Nat.lt_succ_of_le D.kept_le⟩
  exact (FiniteAverage.mean_le _ (fun _ : Sized D.Eligible D.kept => (1:ℝ))
    (fun _ => hf _)).trans_eq (FiniteAverage.mean_const 1)

lemma sampledLiteralMatchingTest_nonneg {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (D : LiteralCut (EvenVertices n)) (f : SimpleGraph (EvenVertices n)→ℝ) (hf : ∀ G,0 ≤ f G) :
    0 ≤ sampledLiteralMatchingTest plus τ D f := by
  rw [← sampledMatchingTest_const plus τ 0]
  exact sampledMatchingTest_mono plus τ (fun p => D.mean_nonneg _ (fun _ => hf _))

lemma sampledLiteralMatchingTest_le_one {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (D : LiteralCut (EvenVertices n)) (f : SimpleGraph (EvenVertices n)→ℝ) (hf : ∀ G,f G ≤ 1) :
    sampledLiteralMatchingTest plus τ D f ≤ 1 := by
  rw [← sampledMatchingTest_const plus τ 1]
  exact sampledMatchingTest_mono plus τ (fun p => D.mean_le_one _ (fun _ => hf _))

lemma sampledIndependentTest_nonneg {n : ℕ} (plus : Bool) (τ : DegreeSample n) (s : EvenVertices n→ℝ)
    (hs : ∀ v,0 ≤ s v ∧ s v ≤ 1) (f : SimpleGraph (EvenVertices n)→ℝ) (hf : ∀ G,0 ≤ f G) :
    0 ≤ sampledIndependentTest plus τ s f := by
  rw [← sampledMatchingTest_const plus τ 0]
  apply sampledMatchingTest_mono
  intro p
  exact Finset.sum_nonneg fun χ _ => mul_nonneg
    (Retention.weight_nonneg _ _ _ (fun v => (hs v).1) (fun v => (hs v).2)) (hf _)

structure LiteralComparison {V : Type} (D : LiteralCut V) (s : V→ℝ) (q B : ℝ) : Prop where
  variance : 1 ≤ (Fintype.card D.Eligible:ℝ)*(D.eligibleRate*(1-D.eligibleRate))
  rates : D.comparisonRates q=s
  exponent : (Fintype.card D.Eligible:ℝ)*((D.eligibleRate-q)^2/(q*(1-q))) ≤ B

lemma sampledLiteralMatchingTest_le_comparison {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (D : LiteralCut (EvenVertices n)) (s : EvenVertices n→ℝ) (q B T : ℝ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (hC : LiteralComparison D s q B)
    (f : SimpleGraph (EvenVertices n)→ℝ)
    (hf₀ : ∀ G,0 ≤ f G) (hf₁ : ∀ G,f G ≤ 1) (hmono : Monotone f ∨ Antitone f) :
    sampledLiteralMatchingTest plus τ D f ≤ 512*(T*sampledIndependentTest plus τ s f+Real.exp B/T) := by
  unfold sampledLiteralMatchingTest sampledIndependentTest
  rw [← sampledMatchingTest_mul,← sampledMatchingTest_const plus τ (Real.exp B/T),
    ← sampledMatchingTest_add,← sampledMatchingTest_mul]
  apply sampledMatchingTest_mono
  intro p
  let g (χ : EvenVertices n→Bool) := f (sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ)
  have hle {χ ψ : EvenVertices n→Bool} (hh : ∀ v,χ v → ψ v) :
      sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ ≤ sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) ψ :=
    fun u v h => ⟨h.1,hh u h.2.1,hh v h.2.2⟩
  have hg : (∀ χ ψ, (∀ v,χ v → ψ v) → g χ ≤ g ψ) ∨
      (∀ χ ψ, (∀ v,χ v → ψ v) → g ψ ≤ g χ) :=
    hmono.elim (fun h => Or.inl (fun _ _ hh => h (hle hh))) (fun h => Or.inr (fun _ _ hh => h (hle hh)))
  have ht := D.mean_le_comparison hC.variance q hq₀ hq₁ T hT g (fun _ => hf₀ _) (fun _ => hf₁ _) hg
  rw [hC.rates] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num))
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hC.exponent) hT.le

def literalClassRadius (n : ℕ) (K : ℝ) : ℝ := K/Real.sqrt (Fintype.card (EvenVertices n):ℝ)

lemma literalClassRadius_pos (n : ℕ) {K : ℝ} (hK : 0 < K) : 0 < literalClassRadius n K := by
  unfold literalClassRadius
  rw [Fintype.card_fin]
  positivity

lemma literalClassRadius_tendsto (K : ℝ) :
    Tendsto (fun n => literalClassRadius n K) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp evenVertices_card_diverges)).const_mul K
  simpa only [div_eq_mul_inv,mul_zero,literalClassRadius] using h

lemma literalClassRadius_not_smaller_than_rounding (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    1/(Fintype.card (EvenVertices n):ℝ) ≤ literalClassRadius n K := by
  let N := (Fintype.card (EvenVertices n):ℝ)
  have hN : 1 ≤ N := by dsimp [N]; rw [Fintype.card_fin]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < N := zero_lt_one.trans_le hN
  have hs : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hN)]⟩
  exact (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hp) hs).trans
    (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _))

lemma literalClassFailure_bound (n : ℕ) {K : ℝ} (hK : 0 < K) :
    degreeSampleMean (fun τ : DegreeSample n => if literalClassRadius n K ≤ sampledClassDistance τ then 1 else 0) ≤ classVarianceConstant/K^2 := by
  have hn : 0 < Fintype.card (EvenVertices n) := by rw [Fintype.card_fin]; positivity
  refine (sampledClassDeviation_bound hn (literalClassRadius_pos n hK)).trans_eq ?_
  congr 1
  unfold literalClassRadius
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

lemma degreeSampleMean_mul {A : Type*} [Fintype A] (c : ℝ) (f : (A→Type3)→ℝ) :
    degreeSampleMean (fun τ => c*f τ)=c*degreeSampleMean f := by
  simp only [degreeSampleMean,mul_left_comm,←Finset.mul_sum]

/-- Changes of order one over the square root of the population are
enough. The discarded initial samples cost arbitrarily little, and
the bounded likelihood second moment transfers any vanishing
independent-deletion failure to its literal fixed-count version. -/
theorem sampled_literal_transfer (plus : Bool) (D : ∀ n,DegreeSample n → LiteralCut (EvenVertices n))
    (s : Type3→Chance) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : ∀ n,SimpleGraph (EvenVertices n)→ℝ) (hf₀ : ∀ n G,0 ≤ f n G)
    (hf₁ : ∀ n G,f n G ≤ 1) (hmono : ∀ n,Monotone (f n) ∨ Antitone (f n))
    (hgood : ∀ K≥1, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ τ : DegreeSample n,
      sampledClassDistance τ < literalClassRadius n K →
      LiteralComparison (D n τ) (fun v => (s (τ v):ℝ)) q B)
    (h : Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledIndependentTest plus τ (fun v => (s (τ v):ℝ)) (f n))) atTop (𝓝 0)) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledLiteralMatchingTest plus τ (D n τ) (f n))) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    exact Eventually.of_forall fun n => ht.trans_le
      (degreeSampleMean_nonneg _ (fun τ => sampledLiteralMatchingTest_nonneg plus τ _ _ (hf₀ n)))
  · intro t ht
    let K := max 1 (1+Real.sqrt (3*classVarianceConstant/t))
    have hK : 1 ≤ K := le_max_left _ _
    have hK₀ : 0 < K := zero_lt_one.trans_le hK
    have hC : 0 ≤ classVarianceConstant :=
      Finset.sum_nonneg fun i _ => mul_nonneg (vertex_pos i).le (sub_nonneg.mpr (vertex_le_one i))
    have hRad : classVarianceConstant/K^2 < t/3 := by
      have hs := le_max_right (1:ℝ) (1+Real.sqrt (3*classVarianceConstant/t))
      have hs' : Real.sqrt (3*classVarianceConstant/t) < K := by dsimp [K] at *; linarith
      have hh := pow_lt_pow_left₀ hs' (Real.sqrt_nonneg _) (by decide : (2:ℕ)≠0)
      rw [Real.sq_sqrt (by positivity)] at hh
      apply (div_lt_iff₀ (sq_pos_of_pos hK₀)).mpr
      rw [div_lt_iff₀ ht] at hh
      nlinarith only [hh]
    obtain ⟨B,hB⟩ := hgood K hK
    let T := 1+1536*Real.exp B/t
    have hT : 0 < T := by dsimp [T]; positivity
    have hb : 0 < t/(1536*T) := by positivity
    have hE : 512*(Real.exp B/T) < t/3 := by
      have he : 1536*Real.exp B/t < T := by dsimp [T]; linarith
      rw [div_lt_iff₀ ht] at he
      have hh : Real.exp B/T < t/1536 := (div_lt_iff₀ hT).mpr (by linarith only [he])
      linarith
    filter_upwards [hB,(tendsto_order.1 h).2 _ hb] with n hn hsmall
    let bad (τ : DegreeSample n) : ℝ := if literalClassRadius n K ≤ sampledClassDistance τ then 1 else 0
    have ht (τ : DegreeSample n) :
        sampledLiteralMatchingTest plus τ (D n τ) (f n) ≤ 512*(T*sampledIndependentTest plus τ (fun v => (s (τ v):ℝ)) (f n)+Real.exp B/T)+bad τ := by
      by_cases hh : literalClassRadius n K ≤ sampledClassDistance τ
      · have h₀ := sampledIndependentTest_nonneg plus τ (fun v => (s (τ v):ℝ))
          (fun v => (s (τ v)).2) (f n) (hf₀ n)
        dsimp only [bad]
        rw [if_pos hh]
        exact (sampledLiteralMatchingTest_le_one plus τ _ _ (hf₁ n)).trans (le_add_of_nonneg_left (by positivity))
      · dsimp only [bad]
        rw [if_neg hh,add_zero]
        exact sampledLiteralMatchingTest_le_comparison plus τ (D n τ) _ _ _ _ hq₀ hq₁ hT
          (hn τ (lt_of_not_ge hh)) (f n) (hf₀ n) (hf₁ n) (hmono n)
    have ha := degreeSampleMean_mono ht
    have he : degreeSampleMean (fun τ : DegreeSample n => 512*(T*sampledIndependentTest plus τ
      (fun v => (s (τ v):ℝ)) (f n)+Real.exp B/T)+bad τ) =
      512*(T*degreeSampleMean (fun τ : DegreeSample n =>
        sampledIndependentTest plus τ (fun v => (s (τ v):ℝ)) (f n))+Real.exp B/T)+degreeSampleMean bad := by
      rw [degreeSampleMean_add,degreeSampleMean_mul,degreeSampleMean_add,
        degreeSampleMean_mul,degreeSampleMean_const]
    rw [he] at ha
    have hbad := (literalClassFailure_bound n hK₀).trans_lt hRad
    have hsmall' := (lt_div_iff₀ (by positivity : (0:ℝ) < 1536*T)).mp hsmall
    exact ha.trans_lt (by linarith only [hbad,hE,hsmall'])

#print axioms sampled_literal_transfer

end Pairing
end
end Newman
