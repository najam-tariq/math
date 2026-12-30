import NT.NetworkScience.DeletionOrdering.SampledMixingConcentration
import NT.NetworkScience.DeletionOrdering.WeightedSimplicityBound

open Finset Filter
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match OneType

def sampledOwner {A : Type*} (τ : A→Type3) (a : SampledStubs τ) : A := a.1

def sampledOwnerEquiv {A : Type*} (τ : A→Type3) (a : A) :
    OwnerFiber (sampledOwner τ) a ≃ Fin (degree (τ a)) where
  toFun x := Fin.cast (congrArg (degree ∘ τ) x.2) x.1.2
  invFun x := ⟨⟨a,x⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨b,j⟩,h⟩
    change b=a at h
    subst b
    rfl
  right_inv _ := rfl

lemma sampledOwner_card {A : Type*} [Fintype A] (τ : A→Type3) (a : A) :
    (Match.ownerStubs (sampledOwner τ) a).card=degree (τ a) := by
  rw [Match.ownerStubs,← Fintype.card_subtype]
  exact (Fintype.card_congr (sampledOwnerEquiv τ a)).trans (Fintype.card_fin _)

def someSampledPairing {n : ℕ} (τ : DegreeSample n) : Bare (SampledStubs τ) :=
  bareOfEven (m := Fintype.card (SampledStubs τ)/2) (by
    have h := sampledStub_even τ (evenVertices_card_even n)
    omega)

def sampledPartition {n : ℕ} (plus : Bool) (τ : DegreeSample n) : ℝ :=
  ∑ p : Bare (SampledStubs τ), edgeWeight (sampledStubColor τ) (endpointTable plus) p

def sampledSimplePartition {n : ℕ} (plus : Bool) (τ : DegreeSample n) : ℝ :=
  ∑ p ∈ matchingSet (IsSimpleMatching (sampledOwner τ)),
    edgeWeight (sampledStubColor τ) (endpointTable plus) p

def sampledSimplicityProbability {n : ℕ} (plus : Bool) (τ : DegreeSample n) : ℝ :=
  sampledSimplePartition plus τ/sampledPartition plus τ

lemma sampledPartition_pos {n : ℕ} (plus : Bool) (τ : DegreeSample n) :
    0<sampledPartition plus τ := by
  have hE : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  have hh (p : Bare (SampledStubs τ)) : 0<edgeWeight (sampledStubColor τ) (endpointTable plus) p :=
    Finset.prod_pos (fun a _ => hE.2.1 _ _)
  exact (hh (someSampledPairing τ)).trans_le
    (Finset.single_le_sum (s := Finset.univ) (fun p _ => (hh p).le) (Finset.mem_univ _))

/-- The conditioning bound is uniform over the initial degree sample,
including atypical degree counts. -/
theorem sampled_simplicity_uniform (plus : Bool) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, ∀ τ : DegreeSample n, c ≤ sampledSimplicityProbability plus τ := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (2*defectBoundConstant 5 (1/100) 1)
  refine ⟨simpleMassConstant 5 J (1/100) 1,simpleMassConstant_pos _ _ _ _,?_⟩
  have hE : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  filter_upwards [eventually_ge_atTop (max 6 (2*(J+4*(5+1)*5)))] with n hn τ
  let K (a b : SampledStubs τ) := Real.sqrt (endpointTable plus (sampledStubColor τ a) (sampledStubColor τ b))
  have hw (p : Bare (SampledStubs τ)) : kernelWeight K p=edgeWeight (sampledStubColor τ) (endpointTable plus) p :=
    (edgeWeight_eq_stubProduct _ _ hE.1 (fun i j => (hE.2.1 i j).le) p).symm
  have hD (a : EvenVertices n) : (Match.ownerStubs (sampledOwner τ) a).card≤5 := by
    rw [sampledOwner_card]
    exact degree_bound _
  have hN := sampledStub_card_ge τ
  rw [Fintype.card_fin] at hN
  have hmass := weighted_simplicity_mass_bound (sampledOwner τ) K (l := 1/100) (u := 1)
    (by norm_num) (by norm_num) (fun a b => endpointKernel_bounds plus (sampledStubColor τ a) (sampledStubColor τ b))
    hD hJ (by omega) (by omega)
  unfold sampledSimplicityProbability
  apply (le_div_iff₀ (sampledPartition_pos plus τ)).mpr
  simpa [totalKernelWeight,restrictedWeight,matchingSet,sampledPartition,sampledSimplePartition,hw] using hmass

def sampledMatchingTest {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Bare (SampledStubs τ)→ℝ) : ℝ :=
  (∑ p : Bare (SampledStubs τ), edgeWeight (sampledStubColor τ) (endpointTable plus) p*f p)/sampledPartition plus τ

def sampledSimpleMatchingTest {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Bare (SampledStubs τ)→ℝ) : ℝ :=
  (∑ p ∈ matchingSet (IsSimpleMatching (sampledOwner τ)),
    edgeWeight (sampledStubColor τ) (endpointTable plus) p*f p)/sampledSimplePartition plus τ

lemma sampledSimpleMatchingTest_nonneg {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Bare (SampledStubs τ)→ℝ) (hf : ∀ p,0≤f p) : 0 ≤ sampledSimpleMatchingTest plus τ f := by
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  have hw (p : Bare (SampledStubs τ)) : 0≤edgeWeight (sampledStubColor τ) (endpointTable plus) p :=
    Finset.prod_nonneg fun a _ => (hE.2.1 _ _).le
  exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (hf p)) (Finset.sum_nonneg fun p _ => hw p)

lemma sampledSimpleMatchingTest_le {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (f : Bare (SampledStubs τ)→ℝ) (hf : ∀ p,0≤f p)
    {c : ℝ} (hc : 0<c) (hprob : c ≤ sampledSimplicityProbability plus τ) :
    sampledSimpleMatchingTest plus τ f ≤ sampledMatchingTest plus τ f/c := by
  let W := sampledPartition plus τ
  let S := sampledSimplePartition plus τ
  have hW : 0<W := sampledPartition_pos plus τ
  have hS : 0<S := (mul_pos hc hW).trans_le ((le_div_iff₀ hW).mp hprob)
  have hE : jointLaw (endpointTable plus) := by cases plus <;> first | exact disassortative_law | exact assortative_law
  let g (p : Bare (SampledStubs τ)) := edgeWeight (sampledStubColor τ) (endpointTable plus) p*f p
  let T := matchingSet (IsSimpleMatching (sampledOwner τ))
  have hg (p : Bare (SampledStubs τ)) : 0≤g p :=
    mul_nonneg (Finset.prod_nonneg fun a _ => (hE.2.1 _ _).le) (hf p)
  apply (le_div_iff₀ hc).2
  change (∑ p ∈ T,g p)/S*c ≤ (∑ p,g p)/W
  calc
    _ ≤ ((∑ p ∈ T,g p)/S)*(S/W) :=
      mul_le_mul_of_nonneg_left hprob (div_nonneg (Finset.sum_nonneg fun p _ => hg p) hS.le)
    _ = (∑ p ∈ T,g p)/W := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hg p)) hW.le

/-- A vanishing nonnegative test under the two-stage sampled matching
law still vanishes when the matching for each sampled degree
assignment is conditioned on simplicity. -/
theorem sampledSimple_transfer (plus : Bool) (f : ∀ n (τ : DegreeSample n),Bare (SampledStubs τ)→ℝ)
    (hf : ∀ n τ p,0≤f n τ p)
    (h : Tendsto (fun n => degreeSampleMean (fun τ => sampledMatchingTest plus τ (f n τ))) atTop (𝓝 0)) :
    Tendsto (fun n => degreeSampleMean (fun τ => sampledSimpleMatchingTest plus τ (f n τ))) atTop (𝓝 0) := by
  obtain ⟨c,hc,hp⟩ := sampled_simplicity_uniform plus
  have h' := h.div_const c
  rw [zero_div] at h'
  refine squeeze_zero' (Eventually.of_forall fun n => degreeSampleMean_nonneg _ (fun τ =>
    sampledSimpleMatchingTest_nonneg plus τ _ (hf n τ))) ?_ h'
  filter_upwards [hp] with n hn
  calc
    _ ≤ degreeSampleMean (fun τ => sampledMatchingTest plus τ (f n τ)/c) :=
      degreeSampleMean_mono (fun τ => sampledSimpleMatchingTest_le plus τ _ (hf n τ) hc (hn τ))
    _ = _ := by simp only [degreeSampleMean,mul_div_assoc,Finset.sum_div]

#print axioms sampled_simplicity_uniform
#print axioms sampledSimple_transfer

end Pairing
end
end Newman
