import NT.NetworkScience.DeletionOrdering.SampledLiteralCuts

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match Retention SubsetSample

def LiteralCut.eligibleRate {V : Type} (D : LiteralCut V) : ℝ :=
  (D.kept:ℝ)/(Fintype.card D.Eligible:ℝ)

lemma LiteralCut.eligibleRate_bounds {V : Type} (D : LiteralCut V) :
    0 ≤ D.eligibleRate ∧ D.eligibleRate ≤ 1 := by
  unfold LiteralCut.eligibleRate
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases h : Fintype.card D.Eligible=0
    · simp [h]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (Nat.cast_le.mpr D.kept_le)

def LiteralCut.productRates {V : Type} (D : LiteralCut V) (v : V) : ℝ :=
  Sum.elim (fun _ => D.eligibleRate) (deterministicRate D.outside) (D.equiv.symm v)

lemma LiteralCut.productRates_eligible {V : Type} (D : LiteralCut V) (a : D.Eligible) :
    D.productRates (D.equiv (Sum.inl a))=D.eligibleRate := by simp [LiteralCut.productRates]

lemma LiteralCut.productRates_outside {V : Type} (D : LiteralCut V) (b : D.Outside) :
    D.productRates (D.equiv (Sum.inr b))=deterministicRate D.outside b := by simp [LiteralCut.productRates]

/-- The random initial classes can change the eligible cardinality.
At the corresponding empirical mean, the fixed-size bound still holds
for every cut and for either monotonic direction. -/
theorem LiteralCut.mean_le_product {V : Type} [Fintype V] [DecidableEq V] (D : LiteralCut V)
    (hv : 1 ≤ (Fintype.card D.Eligible:ℝ)*(D.eligibleRate*(1-D.eligibleRate)))
    (f : (V→Bool)→ℝ) (hf : ∀ χ,0 ≤ f χ)
    (hmono : (∀ χ ψ, (∀ v,χ v → ψ v) → f χ ≤ f ψ) ∨
      (∀ χ ψ, (∀ v,χ v → ψ v) → f ψ ≤ f χ)) :
    D.mean f ≤ 512*Retention.average D.productRates ∅ f := by
  let p := D.eligibleRate
  have hn : Fintype.card D.Eligible≠0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at hv
    norm_num at hv
  have hm : (D.kept:ℝ)=(Fintype.card D.Eligible:ℝ)*p := by
    unfold p LiteralCut.eligibleRate
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  obtain ⟨h₀,h₁⟩ := D.eligibleRate_bounds
  let F (S : Finset D.Eligible) := f (D.flags S)
  have hAvg : Retention.average D.productRates ∅ f =
      Retention.average (fun _ : D.Eligible => p) ∅ (fun χ => F (selected χ)) := by
    rw [average_fixed_outside D.equiv _ p D.outside D.productRates_eligible D.productRates_outside]
    apply congrArg (Retention.average (fun _ : D.Eligible => p) ∅)
    funext χ
    unfold F LiteralCut.flags
    rw [show masksEquivSets.symm (selected χ)=χ from masksEquivSets.symm_apply_apply χ]
  rw [hAvg]
  change fixedSizeMean D.kept F≤_
  rcases hmono with hmono | hmono
  · exact fixedSize_increasing_bound p h₀ h₁ D.kept hm hv F (fun _ => hf _)
      (fun _ _ h => hmono _ _ (D.flags_mono h))
  · exact fixedSize_decreasing_bound p h₀ h₁ D.kept hm hv F (fun _ => hf _)
      (fun _ _ h => hmono _ _ (D.flags_mono h))

def sampledLiteralMatchingTest {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (D : LiteralCut (EvenVertices n)) (f : SimpleGraph (EvenVertices n)→ℝ) : ℝ :=
  sampledMatchingTest plus τ (fun p =>
    D.mean (fun χ => f (sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ)))

def sampledLiteralDirectTest {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (D : LiteralCut (EvenVertices n)) (f : SimpleGraph (EvenVertices n)→ℝ) : ℝ :=
  sampledDirectSimpleTest plus τ (fun G => D.mean (fun χ => f (sampledSiteGraph G χ)))

theorem sampledLiteralMatchingTest_le_product {n : ℕ} (plus : Bool) (τ : DegreeSample n)
    (D : LiteralCut (EvenVertices n)) (f : SimpleGraph (EvenVertices n)→ℝ)
    (hf : ∀ G,0 ≤ f G) (hmono : Monotone f ∨ Antitone f)
    (hv : 1 ≤ (Fintype.card D.Eligible:ℝ)*(D.eligibleRate*(1-D.eligibleRate))) :
    sampledLiteralMatchingTest plus τ D f ≤ 512*sampledMatchingTest plus τ (fun p =>
      Retention.average D.productRates ∅ (fun χ =>
        f (sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ))) := by
  unfold sampledLiteralMatchingTest sampledMatchingTest
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sampledPartition_pos plus τ).le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_left_comm (512:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun a _ => endpoint_nonneg plus _ _)
  apply D.mean_le_product hv _ (fun _ => hf _) ?_
  have hle {χ ψ : EvenVertices n→Bool} (hh : ∀ v,χ v → ψ v) :
      sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) χ ≤ sampledSiteGraph (OneType.matchingGraph (sampledOwner τ) p) ψ :=
    fun u v h => ⟨h.1,hh u h.2.1,hh v h.2.2⟩
  exact hmono.elim (fun h => Or.inl (fun _ _ hχ => h (hle hχ))) (fun h => Or.inr (fun _ _ hχ => h (hle hχ)))

#print axioms LiteralCut.mean_le_product
#print axioms sampledLiteralMatchingTest_le_product

end Pairing
end
end Newman
