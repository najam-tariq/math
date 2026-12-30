import NT.NetworkScience.DeletionOrdering.InternalMatching

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Match

variable {A I : Type*} [Fintype A] [DecidableEq I] {color : A→I} {M : I→I→ℕ}

abbrev Row (color : A→I) (i : I) := {a : A // color a=i}

def rowInternal (p : Full color M) (i : I) : Finset (Row color i) :=
  Finset.univ.filter (fun a => color (p.1 a.1)=i)

lemma mem_rowInternal (p : Full color M) (i : I) (a : Row color i) :
    a∈rowInternal p i ↔ color (p.1 a.1)=i := by simp [rowInternal]

def rowInternalEquiv (p : Full color M) (i : I) :
    {a : Row color i // a∈rowInternal p i} ≃ {a : A // a∈internal p i} where
  toFun a := ⟨a.1.1,(mem_internal p i a.1.1).mpr ⟨a.1.2,(mem_rowInternal p i a.1).mp a.2⟩⟩
  invFun a := by
    have h := (mem_internal p i a.1).mp a.2
    exact ⟨⟨a.1,h.1⟩,(mem_rowInternal p i ⟨a.1,h.1⟩).mpr h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma rowInternal_card (p : Full color M) (i : I) : (rowInternal p i).card=M i i := by
  rw [← Fintype.card_coe,Fintype.card_congr (rowInternalEquiv p i),Fintype.card_coe,internal_card]

abbrev SizedRow (color : A→I) (i : I) (k : ℕ) := {S : Finset (Row color i) // S.card=k}

def internalSample (i : I) (p : Full color M) : SizedRow color i (M i i) :=
  ⟨rowInternal p i,rowInternal_card p i⟩

def rowMove {i : I} {k : ℕ} (S T : SizedRow color i k) : Equiv.Perm (Row color i) :=
  (Fintype.equivOfCardEq (α := ↥S.1) (β := ↥T.1)
    (by simp only [Fintype.card_coe,S.2,T.2])).extendSubtype

lemma rowMove_iff {i : I} {k : ℕ} (S T : SizedRow color i k) (a : Row color i) :
    rowMove S T a∈T.1 ↔ a∈S.1 := by
  let e : ↥S.1 ≃ ↥T.1 := Fintype.equivOfCardEq (by simp only [Fintype.card_coe,S.2,T.2])
  change e.extendSubtype a∈T.1 ↔ a∈S.1
  exact ⟨fun h => by_contra (fun ha => e.extendSubtype_not_mem a ha h), e.extendSubtype_mem a⟩

/-- A permutation of one row extends to a color-preserving
permutation of all stubs, fixing every other row. -/
def extendRow {i : I} (e : Equiv.Perm (Row color i)) : Equiv.Perm A :=
  e.extendDomain (Equiv.refl (Row color i))

@[simp] lemma extendRow_on {i : I} (e : Equiv.Perm (Row color i)) (a : Row color i) :
    extendRow e a.1=(e a).1 :=
  Equiv.Perm.extendDomain_apply_image _ _ a

lemma extendRow_color {i : I} (e : Equiv.Perm (Row color i)) (a : A) :
    color (extendRow e a)=color a := by
  by_cases h : color a=i
  · have he := extendRow_on e ⟨a,h⟩
    change extendRow e a=(e ⟨a,h⟩).1 at he
    rw [he,(e ⟨a,h⟩).2,h]
  · rw [show extendRow e a=a from Equiv.Perm.extendDomain_apply_not_subtype _ _ h]

def fullRelabel (e : Equiv.Perm A) (he : ∀ a, color (e a)=color a) :
    Full color M ≃ Full color M where
  toFun p := ⟨relabel e p.1,valid_relabel p.2 e he⟩
  invFun p := ⟨relabel e.symm p.1,valid_relabel p.2 e.symm
    (fun a => by simpa using (he (e.symm a)).symm)⟩
  left_inv p := Subtype.ext (relabel_cancel e p.1)
  right_inv p := Subtype.ext (relabel_cancel e.symm p.1)

lemma rowInternal_relabel {i : I} (e : Equiv.Perm (Row color i))
    (p : Full color M) (a : Row color i) :
    e a∈rowInternal (fullRelabel (extendRow e) (extendRow_color e) p) i ↔ a∈rowInternal p i := by
  simp only [mem_rowInternal]
  change color (extendRow e (p.1 ((extendRow e).symm (e a).1)))=i ↔ color (p.1 a.1)=i
  rw [extendRow_color e (p.1 ((extendRow e).symm (e a).1))]
  rw [← extendRow_on e a,Equiv.symm_apply_apply]

def rowFiberEquiv {i : I} (S T : SizedRow color i (M i i)) :
    {p : Full color M // internalSample i p=S} ≃
      {p : Full color M // internalSample i p=T} := by
  let e := rowMove S T
  apply Equiv.subtypeEquiv (fullRelabel (extendRow e) (extendRow_color e))
  intro p
  constructor
  · intro h
    apply Subtype.ext
    have hS : rowInternal p i=S.1 := congrArg Subtype.val h
    change rowInternal (fullRelabel (extendRow e) (extendRow_color e) p) i=T.1
    ext a
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [rowInternal_relabel,hS]
    exact (rowMove_iff S T b).symm
  · intro h
    apply Subtype.ext
    have hT : rowInternal (fullRelabel (extendRow e) (extendRow_color e) p) i=T.1 :=
      congrArg Subtype.val h
    change rowInternal p i=S.1
    ext a
    rw [← rowInternal_relabel e p a,hT]
    exact rowMove_iff S T a

/-- The complete uniform colored matching gives a uniform subset of
the right size in the row; no independence approximation is used. -/
theorem row_uniform_count {i : I} (S : SizedRow color i (M i i)) :
    Fintype.card {p : Full color M // internalSample i p=S} *
      Fintype.card (SizedRow color i (M i i)) = Fintype.card (Full color M) := by
  have hc (T : SizedRow color i (M i i)) :
      Fintype.card {p : Full color M // internalSample i p=T} =
      Fintype.card {p : Full color M // internalSample i p=S} :=
    Fintype.card_congr (rowFiberEquiv T S)
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (internalSample (color := color) (M := M) i))
  rw [Fintype.card_sigma] at he
  rw [← he]
  simp only [hc,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,mul_comm]

theorem row_uniform_expectation (i : I) [Nonempty (Full color M)]
    (g : SizedRow color i (M i i)→ℝ) :
    (∑ p : Full color M, g (internalSample i p))/Fintype.card (Full color M) =
      (∑ S, g S)/Fintype.card (SizedRow color i (M i i)) := by
  classical
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (Full color M))
  have hn : 0<(Fintype.card (Full color M):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0<(Fintype.card (SizedRow color i (M i i)):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨internalSample i p₀⟩)
  apply (div_eq_div_iff hn.ne' hm.ne').2
  have he := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Full color M))
    (Finset.univ : Finset (SizedRow color i (M i i))) (internalSample i)
    (fun p => g (internalSample i p))
  have hf : (∑ S, ∑ p∈(Finset.univ.filter (fun p : Full color M => internalSample i p=S)),
      g (internalSample i p)) = ∑ p : Full color M, g (internalSample i p) := by
    simpa using he
  rw [← hf,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hg : (∑ p∈(Finset.univ.filter (fun p : Full color M => internalSample i p=S)),
      g (internalSample i p)) =
      (∑ _p∈(Finset.univ.filter (fun p : Full color M => internalSample i p=S)), g S) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hg,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    mul_right_comm _ (g S)]
  have hc : (Fintype.card {p : Full color M // internalSample i p=S}:ℝ)*
      Fintype.card (SizedRow color i (M i i)) = Fintype.card (Full color M) := by
    exact_mod_cast row_uniform_count S
  rw [hc,mul_comm]

#print axioms row_uniform_expectation
#print axioms row_uniform_count

end Match
end
end Newman
