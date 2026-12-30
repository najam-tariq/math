import NT.NetworkScience.DeletionOrdering.SampledPositiveMargins
import NT.NetworkScience.DeletionOrdering.SampledNegativeCuts
import NT.NetworkScience.DeletionOrdering.MovingPositiveCuts

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match

section
variable {n : ℕ} (τ : DegreeSample n) {M : Counts} {i : Type3}
  {S : Finset (SampledStubs τ)}

lemma sampled_local_siteGraph_le_full (p : GivenInternal (sampledStubColor τ) M i S)
    (χ : EvenVertices n→ Bool) :
    OneType.siteGraph (sampledInternalOwner τ S) (OneType.bareEquiv p.localMatching) χ ≤ ColoredTrace.retainedGraph (sampledLayout τ) p.1 χ := by
  intro u v h
  obtain ⟨⟨hne,a,ha,hb⟩,hu,hv⟩ := h
  exact ⟨⟨hne,a.1,ha,hb⟩,hu,hv⟩

def sampledScaledFailure (p : Full (sampledStubColor τ) M) (χ : EvenVertices n→ Bool) (K : ℝ) : ℝ :=
  if ∃ v, K ≤ 30*((FiniteGraph.component (ColoredTrace.retainedGraph (sampledLayout τ) p χ) v).card:ℝ) then 0 else 1

lemma sampledScaledFailure_nonneg (p : Full (sampledStubColor τ) M) (χ : EvenVertices n→ Bool) (K : ℝ) :
    0 ≤ sampledScaledFailure τ p χ K := by unfold sampledScaledFailure; split_ifs <;> norm_num

lemma sampledScaledFailure_le_one (p : Full (sampledStubColor τ) M) (χ : EvenVertices n→ Bool) (K : ℝ) :
    sampledScaledFailure τ p χ K ≤ 1 := by unfold sampledScaledFailure; split_ifs <;> norm_num

/-- Conditional on the degree class's internal set and the retention
flags, the probability of failing to find a large full component is
bounded by the single-class configuration theorem. -/
theorem sampled_conditional_scaled_failure [Nonempty (GivenInternal (sampledStubColor τ) M i S)]
    [Nonempty (↥S)] (χ : EvenVertices n→ Bool) (η : ℝ) (hη : 0<η)
    (q : ℕ) (hq : 2 ≤ q) (hsmall : (4:ℝ)*5^2 ≤ η*q)
    (hn : 2*q ≤ S.card) (hk : 10 < η*(S.card:ℝ)/(16*(q:ℝ))) :
    FiniteAverage.mean (fun p : GivenInternal (sampledStubColor τ) M i S =>
        sampledScaledFailure τ p.1 χ (η*(S.card:ℝ)/(16*(q:ℝ)))) ≤ (if OneType.explodedExcess (sampledInternalOwner τ S) χ < η*(S.card:ℝ) then 1 else 0) +
      Real.exp (-OneType.giantTilt 5 η*(η*(S.card:ℝ)/(16*(q:ℝ)))) := by
  let p₀ : GivenInternal (sampledStubColor τ) M i S := Classical.choice inferInstance
  let K := η*(S.card:ℝ)/(16*(q:ℝ))
  have hD : ∀ v, OneType.degree (sampledInternalOwner τ S) v ≤ 5 :=
    sampledInternal_degree_cap τ S
  by_cases hm : OneType.explodedExcess (sampledInternalOwner τ S) χ < η*(S.card:ℝ)
  · rw [if_pos hm]
    calc
      _ ≤ FiniteAverage.mean (fun _ : GivenInternal (sampledStubColor τ) M i S => 1) :=
        FiniteAverage.mean_le _ _ (fun p => sampledScaledFailure_le_one τ p.1 χ K)
      _ ≤ _ := by rw [FiniteAverage.mean_const]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [if_neg hm,zero_add]
    let f (p : Bare (↥S)) : ℝ :=
      if ∃ v : EvenVertices n, K ≤ (5:ℝ)*((5+1:ℕ):ℝ)*
        (@FiniteGraph.component (EvenVertices n) _ (Classical.decEq _)
          (OneType.siteGraph (sampledInternalOwner τ S) (OneType.bareEquiv p) χ) _ v).card then 0 else 1
    have hle : FiniteAverage.mean (fun p : GivenInternal (sampledStubColor τ) M i S =>
        sampledScaledFailure τ p.1 χ K) ≤ FiniteAverage.mean f := by
      rw [← GivenInternal.local_uniform_expectation (color := sampledStubColor τ) (M := M) (i := i) (S := S) f]
      apply FiniteAverage.mean_le
      intro p
      unfold f
      split_ifs with h
      · obtain ⟨v,hv⟩ := h
        have hmono := component_card_le_of_le (sampled_local_siteGraph_le_full τ p χ) v
        let G := OneType.siteGraph (sampledInternalOwner τ S) (OneType.bareEquiv p.localMatching) χ
        have hcard : (@FiniteGraph.component (EvenVertices n) _ (Classical.decEq _) G _ v).card =
            (FiniteGraph.component G v).card := congrArg
              (fun d => (@FiniteGraph.component (EvenVertices n) _ d G _ v).card) (Subsingleton.elim _ _)
        change K ≤ (5:ℝ)*((5+1:ℕ):ℝ)*((@FiniteGraph.component (EvenVertices n) _
          (Classical.decEq _) G _ v).card:ℝ) at hv
        rw [hcard] at hv
        have hc : K ≤ 30*((FiniteGraph.component (ColoredTrace.retainedGraph (sampledLayout τ) p.1 χ) v).card:ℝ) := by
          have hh : (30:ℝ)*((FiniteGraph.component (OneType.siteGraph (sampledInternalOwner τ S)
            (OneType.bareEquiv p.localMatching) χ) v).card:ℝ) ≤
            30*((FiniteGraph.component (ColoredTrace.retainedGraph (sampledLayout τ) p.1 χ) v).card:ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmono) (by norm_num)
          exact hv.trans (by norm_num at hh ⊢; exact hh)
        exact le_of_eq (if_pos ⟨v,hc⟩)
      · exact sampledScaledFailure_le_one τ p.1 χ _
    apply hle.trans
    have he := OneType.site_configuration_giant_tail (sampledInternalOwner τ S) p₀.localMatching χ 5
      (by decide) hD η hη (by simpa only [Fintype.card_coe] using le_of_not_gt hm)
      q hq hsmall (by simpa only [Fintype.card_coe] using hn)
      (by simpa only [Fintype.card_coe,Nat.cast_ofNat,show (2:ℝ)*5=10 by norm_num] using hk)
    simpa [OneType.siteNoLargeProbability,Fintype.card_coe,f,K] using he

end

def sampledPositiveScaleFor (plus : Bool) (q : ℕ) (M : Counts) : ℝ :=
  sampledPositiveEta plus*(M (superType plus) (superType plus):ℝ)/(16*(q:ℝ))

theorem sampled_positive_fixed_flags_for_table (plus : Bool) {n q : ℕ} (τ : DegreeSample n) {M : Counts}
    [Nonempty (Full (sampledStubColor τ) M)]
    (hq : 2 ≤ q) (hs : (4:ℝ)*5^2 ≤ sampledPositiveEta plus*q)
    (hsize : 2*q ≤ M (superType plus) (superType plus))
    (hk : 10< sampledPositiveScaleFor plus q M) (χ : EvenVertices n→ Bool) :
    FiniteAverage.mean (fun p : Full (sampledStubColor τ) M =>
        sampledScaledFailure τ p χ (sampledPositiveScaleFor plus q M)) ≤ FiniteAverage.mean (fun p : Full (sampledStubColor τ) M =>
        sampledStubGapFailure τ plus (internal p (superType plus)) χ) +
          Real.exp (-OneType.giantTilt 5 (sampledPositiveEta plus)*sampledPositiveScaleFor plus q M) := by
  classical
  let i := superType plus
  let K := sampledPositiveScaleFor plus q M
  let e := Real.exp (-OneType.giantTilt 5 (sampledPositiveEta plus)*K)
  let key (p : Full (sampledStubColor τ) M) := internal p i
  change FiniteAverage.mean (fun p => sampledScaledFailure τ p χ K) ≤ FiniteAverage.mean (fun p => sampledStubGapFailure τ plus (key p) χ)+e
  rw [← FiniteAverage.mean_const (A := Full (sampledStubColor τ) M) e,
    ← FiniteAverage.mean_add]
  refine FiniteAverage.mean_le_by_fibers key (fun p => sampledScaledFailure τ p χ K)
    (fun S => sampledStubGapFailure τ plus S χ+e) ?_
  intro S hS
  letI : Nonempty (GivenInternal (sampledStubColor τ) M i S) :=
    ⟨Classical.choice hS⟩
  let p : GivenInternal (sampledStubColor τ) M i S := Classical.choice inferInstance
  have hc : S.card=M i i := p.2.symm ▸ internal_card p.1 i
  have hK : K=sampledPositiveEta plus*(S.card:ℝ)/(16*(q:ℝ)) := by
    unfold K sampledPositiveScaleFor
    rw [hc]
  letI : Nonempty (↥S) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,hc]
    exact (show 0<2*q by omega).trans_le (show 2*q ≤ M i i from hsize))
  let equiv : {x // key x=S} ≃ GivenInternal (sampledStubColor τ) M i S :=
    Equiv.refl _
  change FiniteAverage.mean (fun x : {x // key x=S} => sampledScaledFailure τ (equiv x).1 χ K) ≤ _
  rw [FiniteAverage.mean_equiv equiv (fun q => sampledScaledFailure τ q.1 χ K)]
  have hh := sampled_conditional_scaled_failure τ (M := M) (i := i) (S := S) χ (sampledPositiveEta plus) (sampledPositiveEta_pos plus) q hq hs
    (hc.symm ▸ hsize) (hK ▸ hk)
  change _ ≤ sampledStubGapFailure τ plus S χ+e
  rw [← hK] at hh
  exact hh

#print axioms sampled_conditional_scaled_failure
#print axioms sampled_positive_fixed_flags_for_table

end Pairing
end
end Newman
