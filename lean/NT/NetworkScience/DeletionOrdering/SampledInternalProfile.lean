import NT.NetworkScience.DeletionOrdering.SampledInternalDegree

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match SubsetSample FiniteAverage

variable {A : Type*} [Fintype A] (τ : A→ Type3) {M : Counts}

def sampledInternalOwner (S : Finset (SampledStubs τ)) (a : ↥S) : A := sampledOwner τ a.1

/-- Each induced configuration has the original degree cap, for every
choice of internal stub set. -/
lemma sampledInternal_degree_cap (S : Finset (SampledStubs τ)) (v : A) :
    OneType.degree (sampledInternalOwner τ S) v≤5 := by
  let T := OneType.ownerStubs (sampledInternalOwner τ S) v
  let e : ↥S ↪ SampledStubs τ := Function.Embedding.subtype _
  have hs : T.map e ⊆ Match.ownerStubs (sampledOwner τ) v := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    apply (Match.mem_ownerStubs _ _ _).mpr
    exact (OneType.in_ownerStubs (sampledInternalOwner τ S) b v).mp hb
  change T.card≤5
  calc
    _ = (T.map e).card := (Finset.card_map e).symm
    _ ≤ _ := (Finset.card_le_card hs).trans (by rw [sampledOwner_card]; exact degree_bound _)

lemma sampledLabel_mem_internal (p : Full (sampledStubColor τ) M) (i : Type3)
    (a : Row (sampledStubColor τ) i) :
    a∈rowInternal p i ↔ a.1∈internal p i := by
  rw [mem_rowInternal,mem_internal]
  simp only [a.2,true_and]

lemma sampled_internal_owner_degree (p : Full (sampledStubColor τ) M) (i : Type3)
    (v : SampledClass τ i) :
    OneType.degree (sampledInternalOwner τ (internal p i)) v.1=sampledInternalDegree p v := by
  let L := Fin (degree i)
  let T : Finset L := Finset.univ.filter (fun a => readMask (sampledVertexLabels τ v) (rowInternal p i) a)
  let S := internal p i
  let U := OneType.ownerStubs (sampledInternalOwner τ S) v.1
  let f (a : ↥T) : ↥U := by
    have h : sampledVertexLabels τ v a.1∈rowInternal p i := by
      have he := (Finset.mem_filter.mp a.2).2
      simpa [readMask] using he
    let b : ↥S := ⟨(sampledVertexLabels τ v a.1).1,(sampledLabel_mem_internal τ p i _).mp h⟩
    exact ⟨b,(OneType.in_ownerStubs _ _ _).mpr rfl⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply (sampledVertexLabels τ v).injective
    exact Subtype.ext (congrArg (fun w : ↥U => w.1.1) hab)
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨⟨⟨w,j⟩,hS⟩,hU⟩ := a
    have hw : w=v.1 := (OneType.in_ownerStubs (sampledInternalOwner τ S) ⟨⟨w,j⟩,hS⟩ v.1).mp hU
    subst w
    let b : L := Fin.cast (congrArg degree v.2) j
    have he : (sampledVertexLabels τ v b).1=(⟨v.1,j⟩ : SampledStubs τ) := by
      unfold sampledVertexLabels b
      simp only [Function.Embedding.coeFn_mk,Fin.cast_cast]
      rfl
    have hrow : sampledVertexLabels τ v b∈rowInternal p i :=
      (sampledLabel_mem_internal τ p i _).mpr (he.symm ▸ hS)
    have hb : b∈T := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa [readMask] using hrow⟩
    exact ⟨⟨b,hb⟩,Subtype.ext (Subtype.ext he)⟩
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  rw [Fintype.card_coe,Fintype.card_coe] at he
  exact he.symm

lemma sampled_internal_outside_degree (p : Full (sampledStubColor τ) M) (i : Type3)
    (v : A) (hv : τ v≠i) : OneType.degree (sampledInternalOwner τ (internal p i)) v=0 := by
  unfold OneType.degree
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hi := ((mem_internal p i a.1).mp a.2).1
  have he := (OneType.in_ownerStubs _ _ _).mp ha
  exact hv ((congrArg τ he).symm.trans hi)

lemma sampledInternalDegree_le {i : Type3} (p : Full (sampledStubColor τ) M) (v : SampledClass τ i) :
    sampledInternalDegree p v≤ degree i := by
  unfold sampledInternalDegree
  exact (yesCount_le _).trans_eq (Fintype.card_fin _)

def sampledEmpiricalScore (plus : Bool) (p : Full (sampledStubColor τ) M) : ℝ :=
  criticalScore (degree (superType plus)) (superRetention plus)
    (fun k => FiniteAverage.mean (fun v : SampledClass τ (superType plus) => sampledDegreeIndicator k p v))

lemma sampledEmpiricalScore_eq_mean (plus : Bool) (p : Full (sampledStubColor τ) M) :
    sampledEmpiricalScore τ plus p =
      FiniteAverage.mean (fun v : SampledClass τ (superType plus) => scoreTerm (superRetention plus)
        (sampledInternalDegree p v)) := by
  let i := superType plus
  let J := Finset.range (degree i+1)
  change ∑ k∈J, scoreTerm (superRetention plus) k*FiniteAverage.mean (fun v : SampledClass τ i =>
    sampledDegreeIndicator k p v) = _
  simp_rw [← mean_const_mul]
  rw [show (∑ k ∈ J, FiniteAverage.mean (fun v : SampledClass τ i =>
      scoreTerm (superRetention plus) k*sampledDegreeIndicator k p v)) =
    FiniteAverage.mean (fun v : SampledClass τ i => ∑ k ∈ J, scoreTerm (superRetention plus) k*sampledDegreeIndicator k p v) by
    unfold FiniteAverage.mean
    rw [← Finset.sum_div,Finset.sum_comm]]
  apply congrArg FiniteAverage.mean
  funext v
  have hr : sampledInternalDegree p v∈J := Finset.mem_range.mpr (Nat.lt_succ_of_le (sampledInternalDegree_le τ p v))
  simp only [sampledDegreeIndicator,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq,if_pos hr]

/-- The score is the actual mean excess after independent retention,
summed over the sampled class, with zero degree outside it. -/
theorem sampled_expected_explosion (plus : Bool) (p : Full (sampledStubColor τ) M)
    (hv : 0< Fintype.card (SampledClass τ (superType plus))) :
    OneType.expectedExplodedExcess (sampledInternalOwner τ (internal p (superType plus)))
      (fun v => (positiveRetention plus (τ v):ℝ)) =
      (Fintype.card (SampledClass τ (superType plus)):ℝ)*sampledEmpiricalScore τ plus p := by
  let i := superType plus
  let S := internal p i
  let d (v : A) := OneType.degree (sampledInternalOwner τ S) v
  let g (v : A) := (positiveRetention plus (τ v):ℝ)*(d v:ℝ)*((d v:ℝ)-1)-(d v:ℝ)
  change (∑ v,g v)=(Fintype.card (SampledClass τ i):ℝ)*sampledEmpiricalScore τ plus p
  rw [sampledEmpiricalScore_eq_mean,FiniteAverage.mean]
  have hv' : (Fintype.card (SampledClass τ i):ℝ)≠0 := (Nat.cast_pos.mpr hv).ne'
  rw [mul_div_cancel₀ _ hv']
  have hfilter : (∑ v,g v)=∑ v ∈ Finset.univ.filter (fun v => τ v=i), g v := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : τ v=i
    · rw [if_pos h]
    · rw [if_neg h]
      have hd : d v=0 := sampled_internal_outside_degree τ p i v h
      simp [g,hd]
  rw [hfilter,Finset.sum_subtype (p := fun v => τ v=i) _ (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro v _
  have hd : d v.1=sampledInternalDegree p v := sampled_internal_owner_degree τ p i v
  have hi : positiveRetention plus i=superRetention plus := positiveRetention_at plus
  simp only [g,hd,v.2,hi,scoreTerm]

#print axioms sampled_internal_owner_degree
#print axioms sampled_expected_explosion

end Pairing
end
end Newman
