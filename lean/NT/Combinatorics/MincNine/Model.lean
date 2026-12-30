import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Order.PiLex

set_option maxRecDepth 2048

namespace Minc
open Finset
open scoped BigOperators

abbrev I := Fin 9
abbrev Mat := Matrix I I ℕ

def Lines3 (A : Mat) : Prop :=
  (∀ i, (∑ j,A i j)=3) ∧ (∀ j, (∑ i,A i j)=3)

def Binary (A : Mat) : Prop := ∀ i j,A i j≤1

def permute (A : Mat) (p q : Equiv.Perm I) : Mat := A.submatrix p q

theorem permute_lines {A : Mat} (h : Lines3 A) (p q : Equiv.Perm I) :
    Lines3 (permute A p q) := by
  constructor
  · intro i
    exact (Equiv.sum_comp q fun j => A (p i) j).trans (h.1 (p i))
  · intro j
    exact (Equiv.sum_comp p fun i => A i (q j)).trans (h.2 (q j))

theorem permute_permanent (A : Mat) (p q : Equiv.Perm I) :
    (permute A p q).permanent=A.permanent := by
  change ((A.submatrix p id).submatrix id q).permanent=A.permanent
  rw [Matrix.permanent_permute_rows,Matrix.permanent_permute_cols]

theorem entry_bound {A : Mat} (h : Lines3 A) (i j : I) : A i j≤3 := by
  rw [←h.1 i]
  exact single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ j)

structure Row where
  a : I
  b : I
  c : I
deriving DecidableEq, Repr

def Row.val (r : Row) (i : I) : ℕ :=
  (if r.a=i then 1 else 0)+(if r.b=i then 1 else 0)+(if r.c=i then 1 else 0)

def pack (r : I→ℕ) : ℕ := ∑ j,r j*4^j.val

def Row.pack (r : Row) : ℕ := 4^r.a.val+4^r.b.val+4^r.c.val

theorem pack_row (r : Row) : pack r.val=r.pack := by
  simp only [pack,Row.val,Row.pack,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  simp

def rows : List Row :=
  (List.finRange 9).flatMap fun a=>
    (List.finRange 9).flatMap fun b=>
      (List.finRange 9).filterMap fun c=>if a≤b ∧ b≤c then some ⟨a,b,c⟩ else none

theorem row_mem (r : Row) (h₁ : r.a≤r.b) (h₂ : r.b≤r.c) : r∈rows := by
  apply List.mem_flatMap.mpr
  refine ⟨r.a,by simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.b,by simp,?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨r.c,by simp,by simp [h₁,h₂]⟩

private theorem count_tokens {l : List I} (hn : l.Nodup) (r : I→ℕ) (i : I) :
    (l.flatMap fun j=>List.replicate (r j) j).count i=if i∈l then r i else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hn
    by_cases h : a=i
    · subst a
      simp [ih hnd,ha]
    · rw [List.flatMap_cons,List.count_append,List.count_eq_zero_of_not_mem,zero_add,ih hnd]
      · simp [Ne.symm h]
      · exact fun hh=>h (List.mem_replicate.mp hh).2.symm

theorem row_from_sum (r : I→ℕ) (h : ∑ j,r j=3) :
    ∃ t∈rows, t.val=r := by
  let l := (List.finRange 9).flatMap fun j=>List.replicate (r j) j
  have hl : l.length=3 := by
    unfold l
    rw [List.length_flatMap]
    simpa [←List.ofFn_id, List.map_ofFn, List.sum_ofFn] using h
  have hc (i : I) : l.count i=r i := by
    simpa [l] using count_tokens (List.nodup_finRange 9) r i
  let s := l.insertionSort (·≤·)
  have hp : s.Perm l := List.perm_insertionSort _ _
  have hs : s.length=3 := hp.length_eq.trans hl
  have hsort : s.Pairwise (·≤·) := List.pairwise_insertionSort _ _
  obtain ⟨a,b,c,he⟩ : ∃ a b c,s=[a,b,c] := by
    obtain ⟨a,t,ht⟩ := List.exists_cons_of_length_pos (show 0<s.length by omega)
    have hta : t.length=2 := by rw [ht,List.length_cons] at hs; omega
    obtain ⟨b,u,hu⟩ := List.exists_cons_of_length_pos (show 0<t.length by omega)
    have hub : u.length=1 := by rw [hu,List.length_cons] at hta; omega
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hub
    exact ⟨a,b,c,by rw [ht,hu,hc]⟩
  rw [he] at hsort
  have h₁ : a≤b := hsort.rel_head (by simp)
  have h₂ : b≤c := hsort.tail.rel_head (by simp)
  refine ⟨⟨a,b,c⟩,row_mem _ h₁ h₂,funext fun i=> ?_⟩
  have hi := (hp.count_eq i).trans (hc i)
  rw [he] at hi
  simp only [List.count_cons,List.count_nil,beq_iff_eq,zero_add] at hi
  simpa only [Row.val,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi

def key (A : Mat) : Lex (I→ℕ) := toLex fun i=>pack (A i)

def Canonical (A : Mat) : Prop := ∀ p q : Equiv.Perm I, ¬ key (permute A p q)<key A

private theorem lex_min_perm {J : Type*} [Fintype J] [DecidableEq J]
    [LinearOrder J] [WellFoundedLT J] (A : J→J→ℕ) (κ : (J→ℕ)→ℕ) :
    ∃ p q : Equiv.Perm J, ∀ u v : Equiv.Perm J,
      ¬ (toLex (fun i=>κ (fun j=>A (p (u i)) (q (v j)))) :
        Lex (J→ℕ)) < toLex (fun i=>κ (fun j=>A (p i) (q j))) := by
  classical
  obtain ⟨e,_,hmin⟩ := Finset.exists_min_image
    (univ : Finset (Equiv.Perm J×Equiv.Perm J))
    (fun t=>(toLex (fun i=>κ (fun j=>A (t.1 i) (t.2 j))) : Lex (J→ℕ)))
    ⟨(Equiv.refl J,Equiv.refl J),mem_univ _⟩
  exact ⟨e.1,e.2,fun p q=>not_lt_of_ge (hmin (p.trans e.1,q.trans e.2) (mem_univ _))⟩

theorem canonical_repr (A : Mat) :
    ∃ p q : Equiv.Perm I, Canonical (permute A p q) :=
  lex_min_perm A pack

/-- Reorder any columns indistinguishable on the preceding rows, then
move a later row to the selected row. Minimality forbids an improvement. -/
private theorem lex_row_bound {J : Type*} [LinearOrder J] [WellFoundedLT J]
    {A : J→J→ℕ} (κ : (J→ℕ)→ℕ)
    (h : ∀ u v : Equiv.Perm J,
        ¬ (toLex (fun i=>κ (fun j=>A (u i) (v j))) : Lex (J→ℕ)) < toLex (fun i=>κ (A i)))
    (i k : J) (hik : i≤k) (q : Equiv.Perm J) (hq : ∀ t < i,∀ j,A t (q j)=A t j) :
    κ (A i)≤κ (fun j=>A k (q j)) := by
  by_contra hn
  have hl := Nat.lt_of_not_ge hn
  apply h (Equiv.swap i k) q
  refine ⟨i,?_,?_⟩
  · intro j hj
    change κ (fun c=>A (Equiv.swap i k j) (q c))=κ (A j)
    rw [Equiv.swap_apply_of_ne_of_ne hj.ne (ne_of_lt (hj.trans_le hik))]
    exact congrArg κ (funext (hq j hj))
  · change κ (fun j=>A (Equiv.swap i k i) (q j)) < κ (A i)
    rwa [Equiv.swap_apply_left]

theorem canonical_row_bound {A : Mat} (h : Canonical A) (i k : I)
    (hik : i≤k) (q : Equiv.Perm I) (hq : ∀ t < i,∀ j,A t (q j)=A t j) :
    pack (A i)≤pack (fun j=>A k (q j)) :=
  lex_row_bound pack h i k hik q hq

theorem canonical_rows_monotone {A : Mat} (h : Canonical A) {i k : I} (hik : i≤k) :
    pack (A i)≤pack (A k) :=
  canonical_row_bound h i k hik (Equiv.refl I) (fun _ _ _=>rfl)

end Minc
