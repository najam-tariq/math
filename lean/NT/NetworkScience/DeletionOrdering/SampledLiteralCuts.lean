import NT.NetworkScience.DeletionOrdering.SampledPositiveCuts

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match SubsetSample Retention

/-- One uniform tie set with a literal cardinality, plus the sites
that must be kept or removed outside the active class. -/
structure LiteralCut (V : Type) where
  Eligible : Type
  Outside : Type
  [finEligible : Fintype Eligible]
  [decEligible : DecidableEq Eligible]
  [finOutside : Fintype Outside]
  [decOutside : DecidableEq Outside]
  equiv : Eligible ⊕ Outside ≃ V
  outside : Outside→Bool
  kept : ℕ
  kept_le : kept ≤ Fintype.card Eligible

attribute [instance] LiteralCut.finEligible LiteralCut.decEligible LiteralCut.finOutside LiteralCut.decOutside

def LiteralCut.flags {V : Type} (D : LiteralCut V) (S : Finset D.Eligible) : V→Bool :=
  liftFlags D.equiv D.outside (masksEquivSets.symm S)

def LiteralCut.removed {V : Type} (D : LiteralCut V) : ℕ :=
  Fintype.card D.Eligible-D.kept+
    (Finset.univ.filter (fun b : D.Outside => ¬D.outside b)).card

/-- Every outcome of an exact cut has the same verified removed count. -/
theorem LiteralCut.flags_removed {V : Type} [Fintype V] (D : LiteralCut V)
    (S : Finset D.Eligible) (hS : S.card=D.kept) :
    (Finset.univ.filter (fun v => ¬D.flags S v)).card=D.removed := by
  have h := count_equiv D.equiv.symm
    (fun v => ¬D.flags S v)
    (fun x => ¬x.elim (fun a => decide (a∈S)) D.outside)
    (fun v => by unfold LiteralCut.flags liftFlags; rfl)
  rw [h]
  let U := Finset.univ.filter (fun a : D.Eligible => a∉S)
  let W := Finset.univ.filter (fun b : D.Outside => ¬D.outside b)
  have hsplit : (Finset.univ.filter (fun x : D.Eligible ⊕ D.Outside =>
      ¬x.elim (fun a => decide (a∈S)) D.outside))=U.disjSum W := by
    ext x
    cases x <;> simp [U,W]
  have hU : U=Finset.univ \ S := by ext a; simp [U]
  rw [hsplit,Finset.card_disjSum,hU,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,hS]
  rfl

def LiteralCut.mean {V : Type} (D : LiteralCut V) (f : (V→Bool)→ℝ) : ℝ :=
  fixedSizeMean D.kept (fun S => f (D.flags S))

lemma LiteralCut.flags_mono {V : Type} (D : LiteralCut V) {S T : Finset D.Eligible} (h : S⊆T) :
    ∀ v,D.flags S v → D.flags T v := by
  intro v hv
  unfold LiteralCut.flags liftFlags at hv ⊢
  cases he : D.equiv.symm v with
  | inl a =>
    simp only [he,Sum.elim_inl,masksEquivSets,Equiv.coe_fn_symm_mk] at hv ⊢
    exact decide_eq_true (h (of_decide_eq_true hv))
  | inr b =>
    simpa only [he,Sum.elim_inr] using hv

def literalUniformCut (V : Type) [Fintype V] (r : ℕ) : LiteralCut V where
  Eligible := V
  Outside := Empty
  equiv := Equiv.sumEmpty _ _
  outside := Empty.elim
  kept := Fintype.card V-r
  kept_le := Nat.sub_le _ _

lemma literalUniformCut_removed (V : Type) [Fintype V] {r : ℕ} (hr : r ≤ Fintype.card V) :
    (literalUniformCut V r).removed=r := by
  unfold LiteralCut.removed
  change Fintype.card V-(Fintype.card V-r)+(Finset.univ.filter (fun b : Empty => ¬Empty.elim b)).card=r
  rw [Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,add_zero]
  omega

variable {V : Type} [Fintype V] (τ : V→Type3)

def sampledAboveCount (i : Type3) : ℕ := (Finset.univ.filter (fun v => i < τ v)).card

lemma sampledAboveCount_two : sampledAboveCount τ 2=0 := by
  apply Finset.card_eq_zero.mpr
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
  exact not_lt_of_ge (Fin.le_last (τ v))

lemma sampledAboveCount_one : sampledAboveCount τ 1=sampledClassCount τ 2 := by
  unfold sampledAboveCount sampledClassCount
  congr 1
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have h (i : Type3) : 1 < i ↔ i=2 := by fin_cases i <;> decide
  exact h (τ v)

lemma sampledAboveCount_zero :
    sampledAboveCount τ 0=sampledClassCount τ 1+sampledClassCount τ 2 := by
  let S := Finset.univ.filter (fun v => τ v=1)
  let T := Finset.univ.filter (fun v => τ v=2)
  have h : Finset.univ.filter (fun v => (0:Type3) < τ v)=S∪T := by
    ext v
    simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    have hh (i : Type3) : 0 < i ↔ i=1 ∨ i=2 := by fin_cases i <;> decide
    exact hh (τ v)
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have hh : (1:Type3)=2 := ((Finset.mem_filter.mp hv).2).symm.trans (Finset.mem_filter.mp hw).2
    exact (by decide : (1:Type3)≠2) hh
  unfold sampledAboveCount sampledClassCount
  rw [h,Finset.card_union_of_disjoint hdis]

lemma sampledClassCounts_total :
    sampledClassCount τ 0+sampledClassCount τ 1+sampledClassCount τ 2=Fintype.card V := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv τ)
  simpa only [Fintype.card_sigma,Fin.sum_univ_three,sampledClass_card] using h

/-- The active class is selected by the number to remove, including
arbitrary or empty sampled degree classes. -/
def literalTargetClass (r : ℕ) : Type3 :=
  if r ≤ sampledClassCount τ 2 then 2 else
    if r ≤ sampledClassCount τ 2+sampledClassCount τ 1 then 1 else 0

lemma literalTargetClass_fit (r : ℕ) (hr : r ≤ Fintype.card V) :
    sampledAboveCount τ (literalTargetClass τ r) ≤ r ∧
    r ≤ sampledAboveCount τ (literalTargetClass τ r)+sampledClassCount τ (literalTargetClass τ r) := by
  unfold literalTargetClass
  split_ifs with h₂ h₁
  · rw [sampledAboveCount_two,zero_add]
    exact ⟨Nat.zero_le _,h₂⟩
  · rw [sampledAboveCount_one]
    exact ⟨le_of_lt (lt_of_not_ge h₂),h₁⟩
  · rw [sampledAboveCount_zero]
    have ht := sampledClassCounts_total τ
    omega

def literalTargetedCutAt (r : ℕ) (i : Type3) : LiteralCut V where
  Eligible := SampledClass τ i
  Outside := {v : V // τ v≠i}
  equiv := Equiv.sumCompl (fun v => τ v=i)
  outside := fun v => decide (τ v.1 < i)
  kept := sampledClassCount τ i-(r-sampledAboveCount τ i)
  kept_le := (Nat.sub_le _ _).trans_eq (sampledClass_card τ i).symm

def literalTargetedCut (r : ℕ) : LiteralCut V :=
  literalTargetedCutAt τ r (literalTargetClass τ r)

/-- Below the cutoff, every vertex stays; above it, every vertex
goes. A vertex in the cutoff class is kept exactly when selected. -/
theorem literalTargetedCutAt_flags (r : ℕ) (i : Type3)
    (S : Finset (SampledClass τ i)) (v : V) :
    (literalTargetedCutAt τ r i).flags S v =
      if h : τ v=i then decide ((⟨v,h⟩ : SampledClass τ i)∈S) else decide (τ v < i) := by
  let D := literalTargetedCutAt τ r i
  by_cases h : τ v=i
  · let a : D.Eligible := ⟨v,h⟩
    have he : D.equiv (Sum.inl a)=v := rfl
    calc
      _ = D.flags S (D.equiv (Sum.inl a)) := congrArg (D.flags S) he.symm
      _ = decide (a∈S) := liftFlags_inl D.equiv D.outside (masksEquivSets.symm S) a
      _ = _ := by rw [dif_pos h]; rfl
  · let b : D.Outside := ⟨v,h⟩
    have he : D.equiv (Sum.inr b)=v := rfl
    calc
      _ = D.flags S (D.equiv (Sum.inr b)) := congrArg (D.flags S) he.symm
      _ = decide (τ v < i) := liftFlags_inr D.equiv D.outside (masksEquivSets.symm S) b
      _ = _ := by rw [dif_neg h]

lemma outside_removed_count (i : Type3) :
    (Finset.univ.filter (fun v : {v : V // τ v≠i} => ¬decide (τ v.1 < i))).card=sampledAboveCount τ i := by
  let S := Finset.univ.filter (fun v : {v : V // τ v≠i} => ¬decide (τ v.1 < i))
  let e : {v : V // τ v≠i} ↪ V := Function.Embedding.subtype _
  have he : S.map e=Finset.univ.filter (fun v => i < τ v) := by
    ext v
    constructor
    · intro hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
      have hh : ¬τ b.1 < i := by simpa [S] using hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm b.2)⟩
    · intro hv
      have hi := (Finset.mem_filter.mp hv).2
      exact Finset.mem_map.mpr ⟨⟨v,hi.ne'⟩,by simpa [S] using (not_lt_of_ge hi.le),rfl⟩
  change S.card=_
  rw [← Finset.card_map e (s := S),he,sampledAboveCount]

lemma literalTargetedCut_removed (r : ℕ) (hr : r ≤ Fintype.card V) :
    (literalTargetedCut τ r).removed=r := by
  let i := literalTargetClass τ r
  have hfit := literalTargetClass_fit τ r hr
  change Fintype.card (SampledClass τ i)-(sampledClassCount τ i-(r-sampledAboveCount τ i))+
    (Finset.univ.filter (fun v : {v : V // τ v≠i} => ¬decide (τ v.1 < i))).card=r
  rw [sampledClass_card,outside_removed_count]
  change sampledAboveCount τ i ≤ r ∧ r ≤ sampledAboveCount τ i+sampledClassCount τ i at hfit
  omega

/-- Floor rounding of the source removal fractions at every population
size. The cut always removes precisely this number; it has no fallback
rule on atypical initial degree counts. -/
def sampledNegativeRemoved (plus : Bool) (N : ℕ) : ℕ :=
  if plus then 2*N/5 else 27*N/1780

def sampledPositiveRemoved (plus : Bool) (N : ℕ) : ℕ :=
  if plus then 85*N/1780 else 3*N/5

def sampledNegativeLiteralCut {n : ℕ} (τ : DegreeSample n) (plus : Bool) : LiteralCut (EvenVertices n) :=
  let r := sampledNegativeRemoved plus (Fintype.card (EvenVertices n))
  if plus then literalUniformCut _ r else literalTargetedCut τ r

def sampledPositiveLiteralCut {n : ℕ} (τ : DegreeSample n) (plus : Bool) : LiteralCut (EvenVertices n) :=
  let r := sampledPositiveRemoved plus (Fintype.card (EvenVertices n))
  if plus then literalTargetedCut τ r else literalUniformCut _ r

theorem sampledNegativeLiteralCut_removed {n : ℕ} (τ : DegreeSample n) (plus : Bool) :
    (sampledNegativeLiteralCut τ plus).removed=sampledNegativeRemoved plus (Fintype.card (EvenVertices n)) := by
  cases plus
  · apply literalTargetedCut_removed
    unfold sampledNegativeRemoved
    simp only [Bool.false_eq_true,if_false]
    omega
  · apply literalUniformCut_removed
    unfold sampledNegativeRemoved
    simp only [if_true]
    omega

theorem sampledPositiveLiteralCut_removed {n : ℕ} (τ : DegreeSample n) (plus : Bool) :
    (sampledPositiveLiteralCut τ plus).removed=sampledPositiveRemoved plus (Fintype.card (EvenVertices n)) := by
  cases plus
  · apply literalUniformCut_removed
    unfold sampledPositiveRemoved
    simp only [Bool.false_eq_true,if_false]
    omega
  · apply literalTargetedCut_removed
    unfold sampledPositiveRemoved
    simp only [if_true]
    omega

#print axioms LiteralCut.flags_removed
#print axioms literalTargetedCutAt_flags
#print axioms sampledNegativeLiteralCut_removed
#print axioms sampledPositiveLiteralCut_removed

end Pairing
end
end Newman
