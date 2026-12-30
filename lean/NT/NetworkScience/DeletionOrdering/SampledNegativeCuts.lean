import NT.NetworkScience.DeletionOrdering.ColoredSubcriticalBound
import NT.NetworkScience.DeletionOrdering.MovingSubcriticalRows
import NT.NetworkScience.DeletionOrdering.SampledPhaseTransfer

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match

def sampledLayout {n : ℕ} (τ : DegreeSample n) :
    ColoredTrace.Layout (SampledStubs τ) (EvenVertices n) where
  owner := sampledOwner τ
  vertexType := τ
  owned_card := sampledOwner_card τ

lemma sampledLayout_color {n : ℕ} (τ : DegreeSample n) :
    (sampledLayout τ).stubColor=sampledStubColor τ := rfl

def sampledGiantIndicator {n : ℕ} (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : ℝ :=
  if FiniteGraph.hasLinearComponent G ε then 1 else 0

lemma sampledGiantIndicator_nonneg {n : ℕ} (ε : ℝ) (G : SimpleGraph (EvenVertices n)) :
    0≤ sampledGiantIndicator ε G := by unfold sampledGiantIndicator; split_ifs <;> norm_num

lemma sampledGiantIndicator_le_one {n : ℕ} (ε : ℝ) (G : SimpleGraph (EvenVertices n)) :
    sampledGiantIndicator ε G≤1 := by unfold sampledGiantIndicator; split_ifs <;> norm_num

def sampledSiteGraph {n : ℕ} (G : SimpleGraph (EvenVertices n)) (χ : EvenVertices n→Bool) :
    SimpleGraph (EvenVertices n) where
  Adj u v := G.Adj u v ∧ χ u ∧ χ v
  symm := fun _ _ h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  loopless.irrefl := fun _ h => G.loopless.irrefl _ h.1

def sampledGiantAfterSites {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : ℝ :=
  Retention.average (fun v => (subcriticalRetention plus (τ v):ℝ)) ∅
    (fun χ => sampledGiantIndicator ε (sampledSiteGraph G χ))

lemma sampledGiantAfterSites_nonneg {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : 0≤ sampledGiantAfterSites plus τ ε G := by
  unfold sampledGiantAfterSites Retention.average
  exact Finset.sum_nonneg fun χ _ => mul_nonneg
    (Retention.weight_nonneg _ _ _ (fun v => (subcriticalRetention plus (τ v)).2.1)
      (fun v => (subcriticalRetention plus (τ v)).2.2)) (sampledGiantIndicator_nonneg _ _)

lemma sampledGiantAfterSites_le_one {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (ε : ℝ) (G : SimpleGraph (EvenVertices n)) : sampledGiantAfterSites plus τ ε G≤1 := by
  unfold sampledGiantAfterSites
  exact (Retention.average_mono _ _ (fun v => (subcriticalRetention plus (τ v)).2.1)
    (fun v => (subcriticalRetention plus (τ v)).2.2)
    (g := fun _ => (1:ℝ)) (fun _ => sampledGiantIndicator_le_one _ _)).trans_eq
      (Retention.average_const _ _ _)

def sampledConditionalGiant (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts) : ℝ :=
  FiniteAverage.mean (fun p : Full (sampledStubColor τ) M =>
    sampledGiantAfterSites plus τ ε (ColoredTrace.underlying (sampledLayout τ) p))

lemma sampledConditionalGiant_nonneg (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts) :
    0 ≤ sampledConditionalGiant n τ plus ε M := by
  unfold sampledConditionalGiant FiniteAverage.mean
  exact div_nonneg (Finset.sum_nonneg (fun p _ => sampledGiantAfterSites_nonneg plus τ ε _))
    (Nat.cast_nonneg _)

lemma sampledConditionalGiant_le_one (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts)
    (hM : M∈feasibleTables (sampledStubColor τ)) :
    sampledConditionalGiant n τ plus ε M≤1 := by
  letI := feasible_nonempty _ hM
  unfold sampledConditionalGiant
  exact (FiniteAverage.mean_le _ (fun _ : Full (sampledStubColor τ) M => (1:ℝ))
    (fun _ => sampledGiantAfterSites_le_one plus τ ε _)).trans_eq (FiniteAverage.mean_const 1)

lemma sampledConditionalGiant_eq_linear (n : ℕ) (τ : DegreeSample n) (plus : Bool) (ε : ℝ) (M : Counts) :
    sampledConditionalGiant n τ plus ε M=
      linearProbability (ColoredTrace.tableCutGraph (sampledLayout τ) M)
        (ColoredTrace.tableCutWeight (sampledLayout τ) M (subcriticalRetention plus)) ε := by
  unfold sampledConditionalGiant linearProbability sampledGiantAfterSites FiniteAverage.mean Retention.average
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ _
  have he : sampledSiteGraph (ColoredTrace.underlying (sampledLayout τ) p) χ =
      ColoredTrace.retainedGraph (sampledLayout τ) p χ := by ext u v; rfl
  simp only [he,sampledGiantIndicator]
  change (Retention.weight (fun v : EvenVertices n => (subcriticalRetention plus (τ v):ℝ)) ∅ χ *
    (if FiniteGraph.hasLinearComponent (ColoredTrace.retainedGraph (sampledLayout τ) p χ) ε then (1:ℝ) else 0))/
    Fintype.card (Full (sampledStubColor τ) M) =
    (if FiniteGraph.hasLinearComponent (ColoredTrace.retainedGraph (sampledLayout τ) p χ) ε then
      Retention.weight (fun v : EvenVertices n => (subcriticalRetention plus (τ v):ℝ)) ∅ χ /
      Fintype.card (Full (sampledStubColor τ) M) else 0)
  split_ifs <;> simp

/-- Both subcritical cuts survive sampling the initial degrees. For
each positive fraction, with probability tending to one no retained
component occupies that fraction of all vertices, at either endpoint. -/
theorem sampled_subcritical_no_giant (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledMatchingTest plus τ (fun p => sampledGiantAfterSites plus τ ε
        (OneType.matchingGraph (sampledOwner τ) p)))) atTop (𝓝 0) := by
  have he (n : ℕ) (τ : DegreeSample n) :
      sampledMatchingTest plus τ (fun p => sampledGiantAfterSites plus τ ε
        (OneType.matchingGraph (sampledOwner τ) p)) =
        weightedTableMean (sampledStubColor τ) (endpointTable plus)
          (sampledConditionalGiant n τ plus ε) := by
    rw [sampledMatchingTest_eq_tables]
    rfl
  simp_rw [he]
  apply sampled_phase_transfer plus (fun n τ => sampledConditionalGiant n τ plus ε)
    (fun n τ M _ => sampledConditionalGiant_nonneg n τ plus ε M)
    (fun n τ M hM => sampledConditionalGiant_le_one n τ plus ε M hM)
  intro b hb
  have hlim : Tendsto (fun d : ℕ => 20*((9:ℝ)/10)^d) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9:ℝ)/10)
        (by norm_num : (9:ℝ)/10<1)).const_mul 20)
  obtain ⟨d,hd⟩ := ((tendsto_order.1 hlim).2 _ (mul_pos hb hε)).exists
  let N := max (50025*(2*(d+1)+1)) (⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1)
  refine ⟨1/200000,by norm_num,N,?_⟩
  intro n hn τ _ M hM hnear
  let p := Classical.choice (feasible_nonempty _ hM)
  have hlarge : 50025*(2*(d+1)+1)≤Fintype.card (SampledStubs τ) := by
    have hn₁ := (le_max_left (50025*(2*(d+1)+1)) (⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1)).trans hn
    have hcard := sampledStub_card_ge τ
    rw [Fintype.card_fin] at hcard
    omega
  have hc : (FiniteGraph.ballCap 5 (d+1):ℝ)<ε*(Fintype.card (EvenVertices n):ℝ) := by
    rw [Fintype.card_fin]
    have hn' : ⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1≤n :=
      (le_max_right (50025*(2*(d+1)+1)) (⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊+1)).trans hn
    have hh : ((⌈(FiniteGraph.ballCap 5 (d+1):ℝ)/ε⌉₊:ℕ):ℝ)<(n:ℝ) := Nat.cast_lt.mpr hn'
    have hi := (Nat.le_ceil ((FiniteGraph.ballCap 5 (d+1):ℝ)/ε)).trans_lt hh
    have hj := (div_lt_iff₀ hε).mp hi
    have hk : (n:ℝ)≤((2*(n+1):ℕ):ℝ) := by exact_mod_cast (show n≤2*(n+1) by omega)
    exact hj.trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hk hε.le)
  have hRow : ColoredTrace.TableRowBound (sampledLayout τ) M (subcriticalRetention plus) (2*(d+1)) :=
    moving_subcritical_exposure_row plus (sampledStubColor τ) hlarge hnear.le
  rw [sampledConditionalGiant_eq_linear]
  have h := ColoredTrace.conditional_subcritical_bound (sampledLayout τ) p _ d hRow
    (by rw [Fintype.card_fin]; positivity) hε hc
  exact h.trans ((div_le_iff₀ hε).2 hd.le)

/-- The same two negative cuts for the directly weighted simple graph
with independently sampled initial degrees and independent site flags. -/
theorem sampled_simple_subcritical_no_giant (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      sampledDirectSimpleTest plus τ (sampledGiantAfterSites plus τ ε))) atTop (𝓝 0) := by
  have h := sampledSimple_transfer plus (fun _ τ p =>
    sampledGiantAfterSites plus τ ε (OneType.matchingGraph (sampledOwner τ) p))
    (fun _ τ _ => sampledGiantAfterSites_nonneg plus τ ε _) (sampled_subcritical_no_giant plus ε hε)
  simpa only [sampledSimpleMatchingTest_eq_direct] using h

#print axioms sampled_subcritical_no_giant
#print axioms sampled_simple_subcritical_no_giant

end Pairing
end
end Newman
