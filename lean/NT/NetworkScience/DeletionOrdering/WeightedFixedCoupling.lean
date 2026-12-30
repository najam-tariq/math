import NT.NetworkScience.DeletionOrdering.FixedCountComparison
import NT.NetworkScience.DeletionOrdering.FixedOutsideRetention
import NT.NetworkScience.DeletionOrdering.WeightedPhaseReversal

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing
open Match Retention SubsetSample

def fixedFlags {n : ℕ} {A B : Type*} [Fintype A] [DecidableEq A]
    (e : A⊕B ≃ Vertex n) (outside : B→Bool) (S : Finset A) : Vertex n→Bool :=
  liftFlags e outside (masksEquivSets.symm S)

lemma fixedFlags_mono {n : ℕ} {A B : Type*} [Fintype A] [DecidableEq A]
    (e : A⊕B ≃ Vertex n) (outside : B→Bool) {S T : Finset A} (h : S ⊆ T) :
    ∀ v, fixedFlags e outside S v → fixedFlags e outside T v := by
  intro v hv
  unfold fixedFlags liftFlags at hv ⊢
  cases he : e.symm v with
  | inl a =>
    simp only [he,Sum.elim_inl,masksEquivSets,Equiv.coe_fn_symm_mk] at hv ⊢
    exact decide_eq_true (h (of_decide_eq_true hv))
  | inr b =>
    simpa only [he,Sum.elim_inr] using hv

lemma bareSiteGraph_mono_flags {n : ℕ} (p : Bare (Stub n)) {χ ψ : Vertex n→Bool}
    (h : ∀ v, χ v → ψ v) :
    bareSiteGraph p χ ≤ bareSiteGraph p ψ := by
  intro u v hu
  exact ⟨hu.1,h u hu.2.1,h v hu.2.2⟩

lemma giantIndicator_mono {n : ℕ} (ε : ℝ) :
    Monotone (giantIndicator (n := n) ε) := by
  intro G H h
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  unfold giantIndicator
  by_cases hg : FiniteGraph.hasLinearComponent G ε
  · obtain ⟨v,hv⟩ := hg
    have hh : FiniteGraph.hasLinearComponent H ε :=
      ⟨v,hv.trans (Nat.cast_le.mpr (component_card_le_of_le h v))⟩
    rw [if_pos ⟨v,hv⟩,if_pos hh]
  · rw [if_neg hg]; split_ifs <;> norm_num

lemma noGiantIndicator_antitone {n : ℕ} (ε : ℝ) :
    Antitone (noGiantIndicator (n := n) ε) := by
  intro G H h
  have he (J : SimpleGraph (Vertex n)) : noGiantIndicator ε J=1-giantIndicator ε J := by
    unfold noGiantIndicator giantIndicator
    split_ifs <;> norm_num
  rw [he,he]
  exact sub_le_sub_left (giantIndicator_mono ε h) 1

/-- Eq. (29) matching followed by a uniform set of exactly k retained
vertices in the eligible population, with deterministic flags outside. -/
def weightedFixedSiteTest (plus : Bool) (n : ℕ) {A B : Type*}
    [Fintype A] [DecidableEq A] (e : A⊕B ≃ Vertex n) (outside : B→Bool) (k : ℕ)
    (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  (∑ p : Bare (Stub n), edgeWeight stubColor (endpointTable plus) p *
    fixedSizeMean k (fun S => f (bareSiteGraph p (fixedFlags e outside S)))) /
    ∑ p : Bare (Stub n), edgeWeight stubColor (endpointTable plus) p

lemma endpoint_nonneg (plus : Bool) (i j : Type3) : 0 ≤ endpointTable plus i j := by
  cases plus
  · exact (disassortative_law.2.1 i j).le
  · exact (assortative_law.2.1 i j).le

lemma edge_weight_nonneg_site (plus : Bool) {n : ℕ} (p : Bare (Stub n)) :
    0 ≤ edgeWeight stubColor (endpointTable plus) p :=
  Finset.prod_nonneg (fun _ _ => endpoint_nonneg _ _ _)

lemma weightedFixedSiteTest_nonneg (plus : Bool) (n : ℕ) {A B : Type*}
    [Fintype A] [DecidableEq A] (e : A⊕B ≃ Vertex n) (outside : B→Bool) (k : ℕ)
    (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G) :
    0 ≤ weightedFixedSiteTest plus n e outside k f := by
  unfold weightedFixedSiteTest
  exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (edge_weight_nonneg_site plus p)
      (fixedSizeMean_nonneg (fun S => hf _)))
    (Finset.sum_nonneg fun p _ => edge_weight_nonneg_site plus p)

/-- Both monotone graph tests transfer from iid deletion to exactly
fixed counts at the same retention rate. The factor 512 bounds the
failure loss without changing the four phase cut points. -/
theorem weightedFixedSiteTest_le (plus : Bool) (n : ℕ) {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A⊕B ≃ Vertex n) (outside : B→Bool) (k : ℕ) (p : ℝ) (s : Type3→Chance)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hm : (k:ℝ)=(Fintype.card A:ℝ)*p)
    (hv : 1 ≤ (Fintype.card A:ℝ)*(p*(1-p)))
    (ha : ∀ a, (s (e (Sum.inl a)).1:ℝ)=p)
    (hb : ∀ b, (s (e (Sum.inr b)).1:ℝ)=deterministicRate outside b)
    (f : SimpleGraph (Vertex n)→ℝ) (hf₀ : ∀ G,0 ≤ f G) (hf : Monotone f ∨ Antitone f) :
    weightedFixedSiteTest plus n e outside k f ≤ 512*weightedSiteTest plus n s f := by
  unfold weightedFixedSiteTest weightedSiteTest
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun p _ => edge_weight_nonneg_site plus p)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_left_comm (512:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (edge_weight_nonneg_site plus m)
  let F (S : Finset A) := f (bareSiteGraph m (fixedFlags e outside S))
  have he :
      Retention.average (fun v : Vertex n => (s v.1:ℝ)) ∅ (fun χ => f (bareSiteGraph m χ)) =
        Retention.average (fun _ : A => p) ∅ (fun χ => F (selected χ)) := by
    rw [average_fixed_outside e _ p outside ha hb]
    apply congrArg (Retention.average (fun _ : A => p) ∅)
    funext χ
    unfold F fixedFlags
    rw [show masksEquivSets.symm (selected χ)=χ from masksEquivSets.symm_apply_apply χ]
  rw [he]
  change fixedSizeMean k F ≤ _
  rcases hf with hf | hf
  · exact fixedSize_increasing_bound p hp₀ hp₁ k hm hv F (fun _ => hf₀ _)
      (fun _ _ h => hf (bareSiteGraph_mono_flags m (fixedFlags_mono e outside h)))
  · exact fixedSize_decreasing_bound p hp₀ hp₁ k hm hv F (fun _ => hf₀ _)
      (fun _ _ h => hf (bareSiteGraph_mono_flags m (fixedFlags_mono e outside h)))

#print axioms weightedFixedSiteTest_le

end Pairing
end
end Newman
