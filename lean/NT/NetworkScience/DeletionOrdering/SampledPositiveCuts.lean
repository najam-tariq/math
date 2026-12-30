import NT.NetworkScience.DeletionOrdering.SampledPositiveConditional

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match

def sampledNoGiantIndicator {n : ℕ} (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : ℝ :=
  if FiniteGraph.hasLinearComponent G ε then 0 else 1

def sampledNoGiantAfterSites {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : ℝ :=
  Retention.average (fun v => (positiveRetention plus (τ v):ℝ)) ∅
    (fun χ => sampledNoGiantIndicator ε (sampledSiteGraph G χ))

lemma sampledNoGiantAfterSites_nonneg {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : 0≤ sampledNoGiantAfterSites plus τ ε G := by
  unfold sampledNoGiantAfterSites Retention.average
  exact Finset.sum_nonneg fun χ _ => mul_nonneg
    (Retention.weight_nonneg _ _ _ (fun v => (positiveRetention plus (τ v)).2.1)
      (fun v => (positiveRetention plus (τ v)).2.2)) (by
        change 0≤(if FiniteGraph.hasLinearComponent (sampledSiteGraph G χ) ε then (0:ℝ) else 1)
        split_ifs <;> norm_num)

lemma sampledNoGiantAfterSites_le_one {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : sampledNoGiantAfterSites plus τ ε G≤1 := by
  unfold sampledNoGiantAfterSites
  exact (Retention.average_mono _ _ (fun v => (positiveRetention plus (τ v)).2.1)
    (fun v => (positiveRetention plus (τ v)).2.2)
    (g := fun _ => (1:ℝ)) (fun _ => by unfold sampledNoGiantIndicator; split_ifs <;> norm_num)).trans_eq
      (Retention.average_const _ _ _)

def sampledConditionalNoGiant (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts) : ℝ :=
  FiniteAverage.mean (fun p : Full (sampledStubColor τ) M =>
    sampledNoGiantAfterSites plus τ ε (ColoredTrace.underlying (sampledLayout τ) p))

lemma sampledConditionalNoGiant_nonneg (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts) :
    0 ≤ sampledConditionalNoGiant n τ plus ε M := by
  unfold sampledConditionalNoGiant FiniteAverage.mean
  exact div_nonneg (Finset.sum_nonneg (fun p _ => sampledNoGiantAfterSites_nonneg plus τ ε _))
    (Nat.cast_nonneg _)

lemma sampledConditionalNoGiant_le_one (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts)
    (hM : M∈feasibleTables (sampledStubColor τ)) :
    sampledConditionalNoGiant n τ plus ε M≤1 := by
  letI := feasible_nonempty _ hM
  unfold sampledConditionalNoGiant
  exact (FiniteAverage.mean_le _ (fun _ : Full (sampledStubColor τ) M => (1:ℝ))
    (fun _ => sampledNoGiantAfterSites_le_one plus τ ε _)).trans_eq (FiniteAverage.mean_const 1)

def sampledGiantFraction (plus : Bool) (q : ℕ) : ℝ :=
  sampledPositiveEta plus*endpointTable plus (superType plus) (superType plus)/(960*q)

set_option maxHeartbeats 2600000 in
/-- Given converging feasible tables and diverging sampled populations,
the selected internal class grows a component of a fixed fraction of
all original vertices with probability tending to one. -/
theorem sampled_moving_positive_cut (plus : Bool) (q : ℕ) (hq : 2≤ q)
    (hs : (4:ℝ)*5^2≤ sampledPositiveEta plus*q)
    (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n)) (M : ℕ → Counts)
    [∀ n,Nonempty (Full (sampledStubColor (τ n)) (M n))]
    (hsize : Tendsto size atTop atTop)
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (SampledStubs (τ n)))-
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0))
    (hv : ∀ n,2≤ Fintype.card (SampledClass (τ n) (superType plus))) :
    Tendsto (fun n => sampledConditionalNoGiant (size n) (τ n) plus (sampledGiantFraction plus q) (M n))
      atTop (𝓝 0) := by
  let i := superType plus
  let η := sampledPositiveEta plus
  let L := endpointTable plus i i
  let ε := sampledGiantFraction plus q
  let N (n : ℕ) := Fintype.card (SampledStubs (τ n))
  have hη : 0<η := sampledPositiveEta_pos plus
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  have hL : 0< L := hE.2.1 i i
  have hq₀ : 0< q := by omega
  have hε : 0<ε := by unfold ε sampledGiantFraction; exact div_pos (mul_pos hη hL) (by positivity)
  have hN := sampledStub_count_diverges size hsize τ
  have hK := normalized_incidence_cell_limit plus M hNear i i
  have hdiag : Tendsto (fun n => (M n i i:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨r,hr⟩ := exists_nat_ge t
    filter_upwards [SubsetSample.eventually_le_of_ratio_size_pos N (fun n => M n i i)
      L hL hN hK r] with n hn
    exact hr.trans (Nat.cast_le.mpr hn)
  have hScale : Tendsto (fun n => sampledPositiveScaleFor plus q (M n)) atTop atTop := by
    have hh := hdiag.const_mul_atTop (show 0<η/(16*(q:ℝ)) by positivity)
    exact hh.congr' (Eventually.of_forall fun n => by unfold sampledPositiveScaleFor η i; ring)
  have hExp : Tendsto (fun n => Real.exp (-OneType.giantTilt 5 η*sampledPositiveScaleFor plus q (M n)))
      atTop (𝓝 0) := by
    have hh := hScale.const_mul_atTop (OneType.giantTilt_pos 5 hη)
    have hh' := (tendsto_neg_atTop_atBot (G := ℝ)).comp hh
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp hh'
  have hzero := (sampled_gap_failure plus size τ M hsize hNear hv).add hExp
  rw [add_zero] at hzero
  refine squeeze_zero' (Eventually.of_forall fun n => sampledConditionalNoGiant_nonneg _ _ _ _ _) ?_ hzero
  filter_upwards [hScale.eventually (eventually_gt_atTop (10:ℝ)),
    hdiag.eventually (eventually_ge_atTop ((2*q:ℕ):ℝ)),
    (tendsto_order.1 hK).1 (L/2) (by linarith),
    hN.eventually (eventually_gt_atTop (0:ℝ))] with n hlarge hnr hclose hn
  have hsz : 2*q≤ M n i i := Nat.cast_le.mp hnr
  have hclose' : (L/2)*(N n:ℝ) ≤ (M n i i:ℝ) := ((lt_div_iff₀ hn).mp hclose).le
  have hKrel : 30*(ε*(Fintype.card (EvenVertices (size n)):ℝ))≤ sampledPositiveScaleFor plus q (M n) := by
    have hcard : (Fintype.card (EvenVertices (size n)):ℝ)≤(N n:ℝ) := by
      exact_mod_cast sampledStub_card_ge (τ n)
    have he : 30*(ε*(N n:ℝ))=η*((L/2)*(N n:ℝ))/(16*(q:ℝ)) := by
      unfold ε sampledGiantFraction η L i
      ring
    calc
      _ ≤ 30*(ε*(N n:ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard hε.le) (by norm_num)
      _ = _ := he
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclose' hη.le) (by positivity)
  have hc : sampledConditionalNoGiant (size n) (τ n) plus ε (M n) ≤
      FiniteAverage.mean (fun p : Full (sampledStubColor (τ n)) (M n) =>
        Retention.average (fun v => (positiveRetention plus (τ n v):ℝ)) ∅
          (fun χ => sampledScaledFailure (τ n) p χ (sampledPositiveScaleFor plus q (M n)))) := by
    unfold sampledConditionalNoGiant sampledNoGiantAfterSites
    apply FiniteAverage.mean_le
    intro p
    apply Retention.average_mono (fun v : EvenVertices (size n) => (positiveRetention plus (τ n v):ℝ)) ∅
      (fun v => (positiveRetention plus (τ n v)).2.1) (fun v => (positiveRetention plus (τ n v)).2.2)
    intro χ
    have he : sampledSiteGraph (ColoredTrace.underlying (sampledLayout (τ n)) p) χ =
        ColoredTrace.retainedGraph (sampledLayout (τ n)) p χ := by ext u v; rfl
    rw [he]
    unfold sampledNoGiantIndicator sampledScaledFailure
    by_cases h : ∃ v, sampledPositiveScaleFor plus q (M n) ≤
        30*((FiniteGraph.component (ColoredTrace.retainedGraph (sampledLayout (τ n)) p χ) v).card:ℝ)
    · obtain ⟨v,hv⟩ := h
      have hlin : FiniteGraph.hasLinearComponent (ColoredTrace.retainedGraph (sampledLayout (τ n)) p χ) ε :=
        ⟨v,(mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<30)).mp (by simpa only [mul_comm 30] using hKrel.trans hv)⟩
      rw [if_pos hlin,if_pos ⟨v,hv⟩]
    · rw [if_neg h]
      split_ifs <;> norm_num
  refine hc.trans ?_
  rw [FiniteAverage.mean_retention_swap,FiniteAverage.mean_retention_swap,
    ← Retention.average_const (fun v : EvenVertices (size n) => (positiveRetention plus (τ n v):ℝ)) ∅
      (Real.exp (-OneType.giantTilt 5 η*sampledPositiveScaleFor plus q (M n))),← Retention.average_add]
  exact Retention.average_mono (fun v : EvenVertices (size n) => (positiveRetention plus (τ n v):ℝ)) ∅
    (fun v => (positiveRetention plus (τ n v)).2.1) (fun v => (positiveRetention plus (τ n v)).2.2)
    (sampled_positive_fixed_flags_for_table plus (τ n) hq hs hsz hlarge)

lemma sampledClass_card_two_of_near {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    {M : Counts} (p : Full (sampledStubColor τ) M) (hN : 250≤ Fintype.card (SampledStubs τ))
    (hNear : ‖normalizedIncidence M (Fintype.card (SampledStubs τ))-
      (fun z => endpointTable plus z.1 z.2)‖≤1/200000) (i : Type3) :
    2≤ Fintype.card (SampledClass τ i) := by
  have hp : 0< Fintype.card (SampledStubs τ) := by omega
  have h := (moving_table_row_ratio plus (sampledStubColor τ) p hp hNear i i).1
  rw [allType_card_matches_row,sampledRow_card_class] at h
  have hLow : (250:ℝ)≤ Fintype.card (SampledStubs τ) := by exact_mod_cast hN
  have hh : 10≤ Fintype.card (SampledClass τ i)*degree i := by
    exact_mod_cast (show (10:ℝ)≤((Fintype.card (SampledClass τ i)*degree i:ℕ):ℝ) by linarith)
  by_contra! hn
  have hu := Nat.mul_le_mul (show Fintype.card (SampledClass τ i)≤1 by omega) (degree_bound i)
  omega

/-- Both positive cuts hold in the actual two-stage law, under
independent site deletion. -/
theorem sampled_supercritical_giant (plus : Bool) :
    ∃ ε>0, Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledMatchingTest plus τ (fun p => sampledNoGiantAfterSites plus τ ε
        (OneType.matchingGraph (sampledOwner τ) p)))) atTop (𝓝 0) := by
  let η := sampledPositiveEta plus
  have hη : 0<η := sampledPositiveEta_pos plus
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2:ℝ) ((4:ℝ)*5^2/η))
  have hq₂ : 2≤ q := Nat.cast_le.mp ((le_max_left _ _).trans hq.le)
  have hs : (4:ℝ)*5^2≤η*q := by
    have hh := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hq.le)
    linarith only [hh]
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  let ε := sampledGiantFraction plus q
  have hq₀ : 0< q := by omega
  have hε : 0<ε := div_pos (mul_pos hη (hE.2.1 _ _)) (by positivity)
  refine ⟨ε,hε,?_⟩
  have he (n : ℕ) (τ : DegreeSample n) :
      sampledMatchingTest plus τ (fun p => sampledNoGiantAfterSites plus τ ε
        (OneType.matchingGraph (sampledOwner τ) p)) =
      weightedTableMean (sampledStubColor τ) (endpointTable plus) (sampledConditionalNoGiant n τ plus ε) := by
    rw [sampledMatchingTest_eq_tables]
    rfl
  simp_rw [he]
  apply sampled_phase_transfer plus (fun n τ => sampledConditionalNoGiant n τ plus ε)
    (fun n τ M _ => sampledConditionalNoGiant_nonneg n τ plus ε M)
    (fun n τ M hM => sampledConditionalNoGiant_le_one n τ plus ε M hM)
  intro b hb
  let X (n : ℕ) := {x : DegreeSample n × Counts //
    x.2∈feasibleTables (sampledStubColor x.1) ∧ 2≤ Fintype.card (SampledClass x.1 (superType plus))}
  let D (n : ℕ) (x : X n) := ‖normalizedIncidence x.1.2 (Fintype.card (SampledStubs x.1.1))-
    (fun z => endpointTable plus z.1 z.2)‖
  let F (n : ℕ) (x : X n) := sampledConditionalNoGiant n x.1.1 plus ε x.1.2
  have hseq (size : ℕ→ℕ) (x : ∀ n,X (size n)) (hsize : Tendsto size atTop atTop)
      (hNear : Tendsto (fun n => D (size n) (x n)) atTop (𝓝 0)) :
      Tendsto (fun n => F (size n) (x n)) atTop (𝓝 0) := by
    letI (n : ℕ) := feasible_nonempty (sampledStubColor (x n).1.1) (x n).2.1
    exact sampled_moving_positive_cut plus q hq₂ hs size (fun n => (x n).1.1)
      (fun n => (x n).1.2) hsize hNear (fun n => (x n).2.2)
  obtain ⟨r,hr,n₀,hh⟩ := local_uniform_of_dependent_sequences D F (fun _ _ => norm_nonneg _) hseq hb
  refine ⟨min r (1/200000),lt_min hr (by norm_num),max n₀ 125,?_⟩
  intro n hn τ _ M hM hnear
  let p := Classical.choice (feasible_nonempty _ hM)
  have hlarge : 250≤ Fintype.card (SampledStubs τ) := by
    have h₁ := (le_max_right n₀ 125).trans hn
    have hc := sampledStub_card_ge τ
    rw [Fintype.card_fin] at hc
    omega
  have hNear' : ‖normalizedIncidence M (Fintype.card (SampledStubs τ))-
      (fun z => endpointTable plus z.1 z.2)‖≤1/200000 := hnear.le.trans (min_le_right _ _)
  let x : X n := ⟨(τ,M),hM,sampledClass_card_two_of_near plus τ p hlarge hNear' _⟩
  exact hh n ((le_max_left _ _).trans hn) x (hnear.trans_le (min_le_left _ _))

/-- The positive cuts under the direct simple-graph law with the same
independent degree sample and site flags. -/
theorem sampled_simple_supercritical_giant (plus : Bool) :
    ∃ ε>0, Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledDirectSimpleTest plus τ (sampledNoGiantAfterSites plus τ ε))) atTop (𝓝 0) := by
  obtain ⟨ε,hε,h⟩ := sampled_supercritical_giant plus
  refine ⟨ε,hε,?_⟩
  have ht := sampledSimple_transfer plus (fun _ τ p =>
    sampledNoGiantAfterSites plus τ ε (OneType.matchingGraph (sampledOwner τ) p))
    (fun _ τ _ => sampledNoGiantAfterSites_nonneg plus τ ε _) h
  simpa only [sampledSimpleMatchingTest_eq_direct] using ht

#print axioms sampled_moving_positive_cut
#print axioms sampled_supercritical_giant
#print axioms sampled_simple_supercritical_giant

end Pairing
end
end Newman
