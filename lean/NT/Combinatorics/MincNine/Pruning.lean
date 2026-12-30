import NT.Combinatorics.MincNine.Packing
import NT.Combinatorics.MincNine.Search

namespace Minc
open Finset
open scoped BigOperators

def Preserves (g : Keys) (q : Equiv.Perm I) : Prop := ∀ i,g (q i)=g i

theorem swap_preserves {g : Keys} {a b : I} (h : g a=g b) :
    Preserves g (Equiv.swap a b) := by
  intro i
  by_cases hi : i=a
  · subst i; simpa using h.symm
  · by_cases hj : i=b
    · subst i; simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem preserves_comp {g : Keys} {p q : Equiv.Perm I}
    (hp : Preserves g p) (hq : Preserves g q) : Preserves g (p.trans q) :=
  fun i=>(hq (p i)).trans (hp i)

theorem pick_same (g : Keys) (i : I) (ps : List I) :
    g (pick g i ps)=g i := by
  unfold pick
  split_ifs with hp
  · rfl
  · cases hh : (classOf g i).find? (fun t=> !(ps.contains t)) with
    | none => rfl
    | some j =>
      have hm := List.mem_of_find?_eq_some hh
      exact beq_iff_eq.mp (List.mem_filter.mp hm).2

theorem row_swap_val (r : Row) (a b : I) (j : I) :
    (r.swap a b).val j=r.val (Equiv.swap a b j) := by
  simp only [Row.swap,Row.val,Equiv.swap_apply_eq_iff]

theorem normalized_perm (g : Keys) (r : Row) :
    ∃ q : Equiv.Perm I, Preserves g q ∧ (normalize g r).val=fun j=>r.val (q j) := by
  let t := if r.b=r.c then (⟨r.b,r.c,r.a⟩ : Row) else r
  have h₀ : t.val=r.val := by
    unfold t
    split_ifs
    · funext j; simp [Row.val]; omega
    · rfl
  let a := pick g t.a []
  let t₁ := t.swap t.a a
  let b := pick g t₁.b [a]
  let t₂ := t₁.swap t₁.b b
  let c := pick g t₂.c [a,b]
  let q₁ := Equiv.swap t.a a
  let q₂ := Equiv.swap t₁.b b
  let q₃ := Equiv.swap t₂.c c
  have ha : Preserves g q₁ := swap_preserves (pick_same g t.a []).symm
  have hb : Preserves g q₂ := swap_preserves (pick_same g t₁.b [a]).symm
  have hc : Preserves g q₃ := swap_preserves (pick_same g t₂.c [a,b]).symm
  refine ⟨q₃.trans (q₂.trans q₁),preserves_comp hc (preserves_comp hb ha),?_⟩
  funext j
  change (t₂.swap t₂.c c).val j=r.val (q₁ (q₂ (q₃ j)))
  rw [row_swap_val]
  change t₂.val (q₃ j)=_
  rw [show t₂.val (q₃ j)=t₁.val (q₂ (q₃ j)) from row_swap_val ..]
  rw [show t₁.val (q₂ (q₃ j))=t.val (q₁ (q₂ (q₃ j))) from row_swap_val ..,h₀]

def PrefixOK (A : Mat) (i : I) (g : Keys) : Prop :=
  ∀ t < i,∀ a b,g a=g b → A t a=A t b

theorem canonical_normal_bound {A : Mat} (h : Canonical A)
    {i j : I} (hh : i≤j) {g : Keys} (hg : PrefixOK A i g)
    {r s : Row} (hr : A i=r.val) (hs : A j=s.val) :
    r.pack≤(normalize g s).pack := by
  obtain ⟨q,hq,hval⟩ := normalized_perm g s
  have hb := canonical_row_bound h i j hh q (fun t ht x=>hg t ht (q x) x (hq x))
  rw [hr,hs,←hval,pack_row,pack_row] at hb
  exact hb

theorem canonical_sorted_classes {A : Mat} (h : Canonical A) {i : I}
    {g : Keys} (hg : PrefixOK A i g) {r : Row} (hr : A i=r.val) :
    sortedInClasses g r=true := by
  apply List.all_eq_true.mpr
  rintro ⟨j,k⟩ hmem
  obtain ⟨l,_,he⟩ := List.mem_map.mp hmem
  cases he
  apply decide_eq_true
  intro hh
  have hlt : l.castSucc<l.succ := by show l.val<l.val+1; omega
  let q := Equiv.swap l.castSucc l.succ
  have ho := swap_preserves hh
  have hb := canonical_row_bound h i i le_rfl q (fun t ht x=>hg t ht (q x) x (ho x))
  rw [hr] at hb
  by_contra hn
  exact (not_lt_of_ge hb) (pack_swap_lt r.val hlt (Nat.lt_of_not_ge hn))

end Minc
