import Mathlib

open Finset Filter
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section

namespace SubsetSample

variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev Sized (A : Type*) (k : ℕ) := {S : Finset A // S.card=k}

def agrees (yes no : Finset A) (S : Finset A) : Prop :=
  yes⊆S ∧ Disjoint no S

abbrev Available (yes no : Finset A) := {a : A // a∉yes∪no}

def extra (yes no : Finset A) (S : Finset A) : Finset (Available yes no) :=
  Finset.univ.filter (fun a => a.1∈S)

def liftExtra (yes no : Finset A) (T : Finset (Available yes no)) : Finset A :=
  T.map ⟨Subtype.val,Subtype.val_injective⟩

lemma lift_extra (yes no S : Finset A) (hS : agrees yes no S) :
    liftExtra yes no (extra yes no S) = S \ yes := by
  ext a
  unfold liftExtra extra
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp hx).2, fun hh => x.2 (Finset.mem_union_left _ hh)⟩
  · intro h
    obtain ⟨ha,hno⟩ := Finset.mem_sdiff.mp h
    have hh : a∉yes∪no := by
      rw [Finset.mem_union]
      rintro (hy | hn)
      · exact hno hy
      · exact (Finset.disjoint_left.mp hS.2 hn) ha
    exact Finset.mem_map.mpr ⟨⟨a,hh⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩

lemma lift_mem (yes no : Finset A) (T : Finset (Available yes no)) {a : A}
    (ha : a∈liftExtra yes no T) : a∉yes∪no := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  exact x.2

lemma extra_lift_union (yes no : Finset A) (T : Finset (Available yes no)) :
    extra yes no (yes ∪ liftExtra yes no T)=T := by
  ext a
  simp only [extra,liftExtra,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
    Finset.mem_map,Function.Embedding.coeFn_mk]
  constructor
  · rintro (ha | ⟨b,hb,he⟩)
    · exact (a.2 (Finset.mem_union_left _ ha)).elim
    · exact Subtype.ext he ▸ hb
  · intro ha
    exact Or.inr ⟨a,ha,rfl⟩

lemma available_card (yes no : Finset A) (h : Disjoint yes no) :
    Fintype.card (Available yes no) = Fintype.card A-yes.card-no.card := by
  classical
  have he := Fintype.card_subtype_compl (fun a : A => a∈yes∪no)
  change Fintype.card (Available yes no) = Fintype.card A - _ at he
  rw [Fintype.card_coe,Finset.card_union_of_disjoint h,Nat.sub_sub] at *
  exact he

def extraEquiv (yes no : Finset A) (h : Disjoint yes no) (k : ℕ) (hk : yes.card≤k) :
    {S : Sized A k // agrees yes no S.1} ≃ Sized (Available yes no) (k-yes.card) where
  toFun S := ⟨extra yes no S.1.1,by
    have he := congrArg Finset.card (lift_extra yes no S.1.1 S.2)
    rw [liftExtra,Finset.card_map,Finset.card_sdiff_of_subset S.2.1,S.1.2] at he
    exact he⟩
  invFun T := by
    let U := liftExtra yes no T.1
    have hy : Disjoint yes U := Finset.disjoint_left.mpr fun a ha hb =>
      lift_mem yes no T.1 hb (Finset.mem_union_left _ ha)
    have hz : Disjoint no U := Finset.disjoint_left.mpr fun a ha hb =>
      lift_mem yes no T.1 hb (Finset.mem_union_right _ ha)
    have hu : U.card=k-yes.card := (Finset.card_map _).trans T.2
    exact ⟨⟨yes∪U,by rw [Finset.card_union_of_disjoint hy,hu,Nat.add_comm,Nat.sub_add_cancel hk]⟩,
      Finset.subset_union_left,Finset.disjoint_union_right.mpr ⟨h.symm,hz⟩⟩
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    change yes∪liftExtra yes no (extra yes no S.1.1) = S.1.1
    rw [lift_extra yes no S.1.1 S.2,Finset.union_sdiff_of_subset S.2.1]
  right_inv T := Subtype.ext (extra_lift_union yes no T.1)

lemma sized_card (k : ℕ) : Fintype.card (Sized A k)=Nat.choose (Fintype.card A) k := by
  exact Fintype.card_finset_len (α := A) k

/-- Hypergeometric pattern count: a specified live set and a specified
absent set, with no approximation or assumption of independent labels. -/
theorem pattern_count (yes no : Finset A) (h : Disjoint yes no) {k : ℕ} (hk : yes.card≤k) :
    Fintype.card {S : Sized A k // agrees yes no S.1} =
      Nat.choose (Fintype.card A-yes.card-no.card) (k-yes.card) := by
  rw [Fintype.card_congr (extraEquiv yes no h k hk),sized_card,available_card yes no h]

#print axioms pattern_count

end SubsetSample
end
end Newman
