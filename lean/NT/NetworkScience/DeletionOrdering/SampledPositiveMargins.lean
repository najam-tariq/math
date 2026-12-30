import NT.NetworkScience.DeletionOrdering.SampledInternalProfile
import NT.NetworkScience.DeletionOrdering.PositiveGaps

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing
open Match SubsetSample

set_option maxHeartbeats 1500000 in
theorem sampled_empirical_margin (plus : Bool)
    (size : ℕ → ℕ) (τ : ∀ n,DegreeSample (size n)) (M : ℕ → Counts)
    [∀ n, Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hsize : Tendsto size atTop atTop)
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0))
    (hv : ∀ n,2≤ Fintype.card (SampledClass (τ n) (superType plus))) :
    Tendsto (fun n => FiniteAverage.mean (fun p : Full (sampledStubColor (τ n)) (M n) =>
        if sampledEmpiricalScore (τ n) plus p ≤ limitScore plus/2 then 1 else 0)) atTop (𝓝 0) := by
  classical
  let i := superType plus
  let d := degree i
  let s := (superRetention plus:ℝ)
  let g := fun k => binomialMass d k (internalParameter plus i)
  let J := Finset.range (d+1)
  let C := ∑ k∈J, |scoreTerm s k|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hg : 0< criticalScore d s g := binomialScore_pos plus
  let δ := criticalScore d s g / (2*(C+1))
  have hδ : 0<δ := div_pos hg (by linarith)
  have hdC : δ*C< criticalScore d s g-limitScore plus/2 := by
    change δ*C< criticalScore d s g-criticalScore d s g/2
    have hc : (2*(C+1):ℝ)>0 := by linarith
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hc).2
    have he := mul_lt_mul_of_pos_left (show C< C+1 by linarith) hg
    nlinarith only [he]
  let f (n : ℕ) (p : Full (sampledStubColor (τ n)) (M n)) (k : ℕ) :=
    FiniteAverage.mean (fun v : SampledClass (τ n) i => sampledDegreeIndicator k p v)
  have hl (k : ℕ) : Tendsto
      (fun n => FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0))
      atTop (𝓝 0) := sampled_empirical_internal_degree plus i k size τ M hsize hNear hv hδ
  have hsum : Tendsto
      (fun n => ∑ k∈J, FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum J (fun k _ => hl k)
  apply squeeze_zero (fun n => div_nonneg
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)) _ hsum
  intro n
  change FiniteAverage.mean (fun p => if criticalScore d s (f n p) ≤ limitScore plus/2 then (1:ℝ) else 0) ≤ _
  rw [← show FiniteAverage.mean (fun p => ∑ k∈J, if δ ≤ |f n p k-g k| then (1:ℝ) else 0) =
      ∑ k∈J, FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0) by
    unfold FiniteAverage.mean
    rw [← Finset.sum_div,Finset.sum_comm]]
  apply FiniteAverage.mean_le
  intro p
  split_ifs with hb
  · have hex : ∃ k∈J, δ ≤ |f n p k-g k| := by
      by_contra! hn
      exact hb.not_gt (score_gt_of_close hdC (fun k hk => (hn k hk).le))
    obtain ⟨k,hk,h⟩ := hex
    have hs := Finset.single_le_sum (s := J)
      (f := fun k => if δ ≤ |f n p k-g k| then (1:ℝ) else 0)
      (fun j _ => by
        change 0 ≤ (if δ ≤ |f n p j-g j| then (1:ℝ) else 0)
        split_ifs <;> norm_num) hk
    simpa only [if_pos h] using hs
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
def sampledClassRate (plus : Bool) : ℝ :=
  marginal (superType plus)/(degree (superType plus):ℝ)

lemma sampledClassRate_pos (plus : Bool) : 0< sampledClassRate plus :=
  div_pos (marginal_pos _) (Nat.cast_pos.mpr (Nat.zero_lt_succ _))

def sampledPositiveEta (plus : Bool) : ℝ :=
  limitScore plus*sampledClassRate plus/8

lemma sampledPositiveEta_pos (plus : Bool) : 0< sampledPositiveEta plus :=
  div_pos (mul_pos (binomialScore_pos plus) (sampledClassRate_pos plus)) (by norm_num)

def sampledStubGapFailure {A : Type*} [Fintype A] [DecidableEq A] (τ : A→ Type3) (plus : Bool)
    (S : Finset (SampledStubs τ)) (χ : A→ Bool) : ℝ :=
  if OneType.explodedExcess (sampledInternalOwner τ S) χ < sampledPositiveEta plus*(S.card:ℝ) then 1 else 0

def sampledScoreFailure {A : Type*} [Fintype A] (τ : A→ Type3) (plus : Bool) {M : Counts}
    (p : Full (sampledStubColor τ) M) : ℝ :=
  if sampledEmpiricalScore τ plus p ≤ limitScore plus/2 then 1 else 0

lemma sampled_class_fraction_limit (plus : Bool) (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n))
    (M : ℕ→ Counts) [∀ n,Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (SampledClass (τ n) (superType plus)):ℝ)/
        ((Fintype.card (SampledStubs (τ n))):ℝ)) atTop (𝓝 (sampledClassRate plus)) := by
  let i := superType plus
  have hd : (degree i:ℝ)≠0 := (Nat.cast_pos.mpr (Nat.zero_lt_succ _)).ne'
  have hh := (sampled_row_fraction_limit plus size τ M hNear i).div_const (degree i:ℝ)
  apply hh.congr
  intro n
  unfold sampledStubFraction
  rw [sampledRow_card_class,Nat.cast_mul]
  calc
    _ = (((Fintype.card (SampledClass (τ n) i):ℝ)*(degree i:ℝ))/(degree i:ℝ))/
        (Fintype.card (SampledStubs (τ n)):ℝ) := by ring
    _ = _ := by rw [mul_div_cancel_right₀ _ hd]

/-- Independent site flags preserve a gap of order the total number
of stubs. Only a lower bound on the selected class's actual population
is used, with a variance bound uniform in the internal configuration. -/
theorem sampled_conditional_gap_failure_bound {A : Type*} [Fintype A] [DecidableEq A] (τ : A→ Type3)
    (plus : Bool) {M : Counts} (p : Full (sampledStubColor τ) M)
    (hN : 0< Fintype.card (SampledStubs τ))
    (hv : 0< Fintype.card (SampledClass τ (superType plus)))
    (hClass : sampledClassRate plus/2*(Fintype.card (SampledStubs τ):ℝ) ≤
      (Fintype.card (SampledClass τ (superType plus)):ℝ)) :
    Retention.average (fun v => (positiveRetention plus (τ v):ℝ)) ∅
      (sampledStubGapFailure τ plus (internal p (superType plus))) ≤ sampledScoreFailure τ plus p+
      (5^4/(sampledPositiveEta plus)^2)/(Fintype.card (SampledStubs τ):ℝ) := by
  let N : ℝ := Fintype.card (SampledStubs τ)
  let η := sampledPositiveEta plus
  let i := superType plus
  let S := internal p i
  let s (v : A) := (positiveRetention plus (τ v):ℝ)
  let l := limitScore plus
  let Vc : ℝ := Fintype.card (SampledClass τ i)
  have hη : 0<η := sampledPositiveEta_pos plus
  have hN' : 0< N := Nat.cast_pos.mpr hN
  have hl : 0< l := binomialScore_pos plus
  have err : 0≤(5^4/η^2)/N := by positivity
  by_cases hbad : sampledEmpiricalScore τ plus p ≤ limitScore plus/2
  · simp only [sampledScoreFailure,if_pos hbad]
    refine (Retention.average_mono s ∅ (fun v => (positiveRetention plus (τ v)).2.1)
      (fun v => (positiveRetention plus (τ v)).2.2) (g := fun _ => 1) ?_).trans ?_
    · intro χ
      unfold sampledStubGapFailure
      split_ifs <;> norm_num
    · rw [Retention.average_const]
      exact le_add_of_nonneg_right err
  · simp only [sampledScoreFailure,if_neg hbad,zero_add]
    have hExp : 2*η*N ≤ OneType.expectedExplodedExcess (sampledInternalOwner τ S) s := by
      change 2*η*N≤ OneType.expectedExplodedExcess (sampledInternalOwner τ (internal p (superType plus))) s
      rw [sampled_expected_explosion τ plus p hv]
      change 2*η*N≤ Vc*sampledEmpiricalScore τ plus p
      calc
        _ = (sampledClassRate plus/2*N)*(l/2) := by dsimp [η,l,sampledPositiveEta]; ring
        _ ≤ Vc*(l/2) := mul_le_mul_of_nonneg_right hClass (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hbad)) (Nat.cast_nonneg _)
    have hS : (S.card:ℝ)≤N := by
      change (S.card:ℝ)≤(Fintype.card (SampledStubs τ):ℝ)
      exact_mod_cast Finset.card_le_univ S
    have hgap : η*(S.card:ℝ)≤η*N := mul_le_mul_of_nonneg_left hS hη.le
    have hden : 0<η*N := mul_pos hη hN'
    refine (Retention.average_mono s ∅ (fun v => (positiveRetention plus (τ v)).2.1)
      (fun v => (positiveRetention plus (τ v)).2.2)
      (g := fun χ => if η*N≤ |OneType.explodedExcess (sampledInternalOwner τ S) χ -
        OneType.expectedExplodedExcess (sampledInternalOwner τ S) s| then 1 else 0) ?_).trans ?_
    · intro χ
      change (if OneType.explodedExcess (sampledInternalOwner τ S) χ < η*(S.card:ℝ)
        then (1:ℝ) else 0) ≤
        (if η*N≤ |OneType.explodedExcess (sampledInternalOwner τ S) χ -
          OneType.expectedExplodedExcess (sampledInternalOwner τ S) s| then (1:ℝ) else 0)
      by_cases hg : OneType.explodedExcess (sampledInternalOwner τ S) χ < η*(S.card:ℝ)
      · have hh := hg.trans_le hgap
        have hab : η*N≤ |OneType.explodedExcess (sampledInternalOwner τ S) χ -
            OneType.expectedExplodedExcess (sampledInternalOwner τ S) s| := by
          refine le_trans ?_ (neg_le_abs _)
          linarith only [hh,hExp]
        rw [if_pos hg,if_pos hab]
      · rw [if_neg hg]
        split_ifs <;> norm_num
    · refine (OneType.exploded_deviation_bound (sampledInternalOwner τ S) s 5
        (fun v => (positiveRetention plus (τ v)).2.1) (fun v => (positiveRetention plus (τ v)).2.2)
        (sampledInternal_degree_cap τ S) hden).trans ?_
      have hA : (Fintype.card A:ℝ)≤N := by
        change (Fintype.card A:ℝ)≤(Fintype.card (SampledStubs τ):ℝ)
        exact_mod_cast sampledStub_card_ge τ
      calc
        _ ≤ N*(5:ℝ)^4/(η*N)^2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by norm_num)) (sq_nonneg _)
        _ = _ := by
          change N*(5:ℝ)^4/(η*N)^2=(5^4/η^2)/N
          field_simp

theorem sampled_gap_failure (plus : Bool) (size : ℕ → ℕ) (τ : ∀ n,DegreeSample (size n))
    (M : ℕ → Counts) [∀ n,Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hsize : Tendsto size atTop atTop)
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0))
    (hv : ∀ n,2≤ Fintype.card (SampledClass (τ n) (superType plus))) :
    Tendsto (fun n => FiniteAverage.mean
      (fun p : Full (sampledStubColor (τ n)) (M n) =>
        Retention.average (fun v => (positiveRetention plus (τ n v):ℝ)) ∅
          (sampledStubGapFailure (τ n) plus (internal p (superType plus))))) atTop (𝓝 0) := by
  let C : ℝ := 5^4/(sampledPositiveEta plus)^2
  let N (n : ℕ) := Fintype.card (SampledStubs (τ n))
  let i := superType plus
  have hn := sampledStub_count_diverges size hsize τ
  have hc := sampled_class_fraction_limit plus size τ M hNear
  have hClass : ∀ᶠ n in atTop, sampledClassRate plus/2*(N n:ℝ) ≤ (Fintype.card (SampledClass (τ n) i):ℝ) := by
    have hh := (tendsto_order.1 hc).1 _ (show sampledClassRate plus/2 < sampledClassRate plus by
      have h := sampledClassRate_pos plus
      linarith)
    filter_upwards [hh,hn.eventually (eventually_gt_atTop (0:ℝ))] with n hn' hn0
    exact (le_div_iff₀ hn0).mp hn'.le
  have he : Tendsto (fun n => C/(N n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hn).const_mul C
  have hl := (sampled_empirical_margin plus size τ M hsize hNear hv).add he
  rw [add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Finset.sum_nonneg ?_) (Nat.cast_nonneg _)) ?_ hl
  · intro p _
    unfold Retention.average
    exact Finset.sum_nonneg fun χ _ => mul_nonneg (Retention.weight_nonneg _ _ _
      (fun v => (positiveRetention plus (τ n v)).2.1) (fun v => (positiveRetention plus (τ n v)).2.2))
      (by unfold sampledStubGapFailure; split_ifs <;> norm_num)
  · filter_upwards [hClass,hn.eventually (eventually_gt_atTop (0:ℝ))] with n hcn hn0
    change _ ≤ FiniteAverage.mean (sampledScoreFailure (τ n) plus)+C/(N n:ℝ)
    rw [← FiniteAverage.mean_const (A := Full (sampledStubColor (τ n)) (M n))
      (C/(N n:ℝ)),← FiniteAverage.mean_add]
    exact FiniteAverage.mean_le _ _ (fun p => sampled_conditional_gap_failure_bound (τ n) plus p
      (Nat.cast_pos.mp hn0) (zero_lt_two.trans_le (hv n)) hcn)

#print axioms sampled_conditional_gap_failure_bound
#print axioms sampled_gap_failure

end Pairing
end
end Newman
