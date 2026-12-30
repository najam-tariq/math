import NT.NetworkScience.DeletionOrdering.SampledWeightedLaws
import NT.NetworkScience.DeletionOrdering.WeightedPhaseAverage
import NT.NetworkScience.DeletionOrdering.DirectSimplePhaseReversal

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match OneType

lemma sampledMean_le_bad {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Counts→ℝ) (bad : Counts→Prop) {b : ℝ} (hb : 0≤b)
    (hle : ∀ M ∈ feasibleTables (sampledStubColor τ),f M≤1)
    (hgood : ∀ M ∈ feasibleTables (sampledStubColor τ),¬bad M → f M≤b) :
    weightedTableMean (sampledStubColor τ) (endpointTable plus) f ≤
      b+weightedTableProbability (sampledStubColor τ) (endpointTable plus) bad := by
  let p := someSampledPairing τ
  let M := incidenceTable (sampledStubColor τ) p
  let p₀ := conditionedTableEquiv (sampledStubColor τ) M ⟨p,rfl⟩
  have hE : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  exact weightedTableMean_le_bad _ _ hE.2.1 M p₀ f bad b hb hle hgood

lemma sampledMean_le_one {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Counts→ℝ) (hle : ∀ M ∈ feasibleTables (sampledStubColor τ),f M≤1) :
    weightedTableMean (sampledStubColor τ) (endpointTable plus) f≤1 := by
  have h := sampledMean_le_bad plus τ f (fun _ => False) zero_le_one hle (fun M hm _ => hle M hm)
  simpa [weightedTableProbability] using h

/-- A conditional test that vanishes uniformly near the target and
near the prescribed stub margins still vanishes after independently
sampling the initial degrees and then applying Eq. (29). -/
theorem sampled_phase_transfer (plus : Bool) (f : ∀ n, DegreeSample n → Counts → ℝ)
    (h₀ : ∀ n τ M, M∈feasibleTables (sampledStubColor τ) → 0≤f n τ M)
    (h₁ : ∀ n τ M, M∈feasibleTables (sampledStubColor τ) → f n τ M≤1)
    (hnear : ∀ b>0, ∃ r>0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ τ : DegreeSample n,
      ‖sampledStubFraction τ-marginal‖<r → ∀ M∈feasibleTables (sampledStubColor τ),
      ‖normalizedIncidence M (Fintype.card (SampledStubs τ))-
        (fun z => endpointTable plus z.1 z.2)‖<r → f n τ M≤b) :
    Tendsto (fun n => degreeSampleMean (fun τ : DegreeSample n =>
      weightedTableMean (sampledStubColor τ) (endpointTable plus) (f n τ))) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    exact Eventually.of_forall fun n => ht.trans_le (degreeSampleMean_nonneg _ (fun τ =>
      weightedTableMean_nonneg _ _ _ (h₀ n τ)))
  · intro t ht
    have hb : 0<t/3 := by linarith
    obtain ⟨r,hr,n₀,hnear'⟩ := hnear _ hb
    have hMargin := sampledMarginFailure_tendsto r hr
    have hTable := sampled_mixing_tables_concentrate plus r hr
    filter_upwards [eventually_ge_atTop n₀,(tendsto_order.1 hMargin).2 _ hb,
      (tendsto_order.1 hTable).2 _ hb] with n hn hSmallM hSmallT
    let g (τ : DegreeSample n) : ℝ := if r≤‖sampledStubFraction τ-marginal‖ then 1 else 0
    have hpoint (τ : DegreeSample n) : weightedTableMean (sampledStubColor τ) (endpointTable plus) (f n τ)≤
        (t/3+sampledTableFailure plus τ r)+g τ := by
      by_cases h : r≤‖sampledStubFraction τ-marginal‖
      · refine (sampledMean_le_one plus τ _ (h₁ n τ)).trans ?_
        have hnon := sampledTableFailure_nonneg plus τ r
        dsimp [g]
        rw [if_pos h]
        linarith
      · dsimp [g]
        rw [if_neg h,add_zero]
        exact sampledMean_le_bad plus τ (f n τ) _ hb.le (h₁ n τ)
          (fun M hM hm => hnear' n hn τ (lt_of_not_ge h) M hM (lt_of_not_ge hm))
    have h := degreeSampleMean_mono hpoint
    rw [degreeSampleMean_add,degreeSampleMean_add,degreeSampleMean_const] at h
    change degreeSampleMean _ ≤ t/3+degreeSampleMean (fun τ : DegreeSample n => sampledTableFailure plus τ r)+
      sampledMarginFailure n r at h
    exact h.trans_lt (by linarith)

lemma sampledMatchingTest_eq_tables {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Bare (SampledStubs τ)→ℝ) :
    sampledMatchingTest plus τ f =
    weightedTableMean (sampledStubColor τ) (endpointTable plus)
      (fun M => FiniteAverage.mean fun p : Full (sampledStubColor τ) M =>
        f ((conditionedTableEquiv (sampledStubColor τ) M).symm p).1) := by
  have hE : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  exact (weightedTableMean_eq _ _ hE.1 (fun i j => (hE.2.1 i j).le) f).symm

def sampledDirectSimpleTest {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : SimpleGraph (EvenVertices n)→ℝ) : ℝ :=
  (∑ G : DegreeGraphs (sampledOwner τ),directGraphWeight τ (endpointTable plus) (endpointSymm plus) G.1*f G.1)/
    ∑ G : DegreeGraphs (sampledOwner τ),directGraphWeight τ (endpointTable plus) (endpointSymm plus) G.1

/-- On each random degree assignment, the conditioned matching law
pushes to the direct Eq. (29) simple-graph law for those sampled degrees. -/
theorem sampledSimpleMatchingTest_eq_direct {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : SimpleGraph (EvenVertices n)→ℝ) :
    sampledSimpleMatchingTest plus τ (fun p => f (matchingGraph (sampledOwner τ) p)) =
      sampledDirectSimpleTest plus τ f := by
  have hc : τ ∘ sampledOwner τ=sampledStubColor τ := rfl
  have he (g : SimpleGraph (EvenVertices n)→ℝ) :
      (∑ p ∈ matchingSet (IsSimpleMatching (sampledOwner τ)),
        edgeWeight (sampledStubColor τ) (endpointTable plus) p*g (matchingGraph (sampledOwner τ) p)) =
        (labelingFactor (sampledOwner τ):ℝ)*
          (∑ G : DegreeGraphs (sampledOwner τ),directGraphWeight τ (endpointTable plus) (endpointSymm plus) G.1*g G.1) := by
    have h := simple_graph_weight_sum (sampledOwner τ) τ (endpointTable plus) (endpointSymm plus) g
    rw [hc] at h
    exact h
  have hden : sampledSimplePartition plus τ=(labelingFactor (sampledOwner τ):ℝ)*
      (∑ G : DegreeGraphs (sampledOwner τ),directGraphWeight τ (endpointTable plus) (endpointSymm plus) G.1) := by
    simpa only [mul_one,sampledSimplePartition] using he (fun _ => 1)
  have hp : 0<labelingFactor (sampledOwner τ) := by
    unfold labelingFactor
    exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
  unfold sampledSimpleMatchingTest sampledDirectSimpleTest
  rw [he f,hden,mul_div_mul_left _ _ (Nat.cast_pos.mpr hp).ne']

#print axioms sampled_phase_transfer
#print axioms sampledSimpleMatchingTest_eq_direct

end Pairing
end
end Newman
