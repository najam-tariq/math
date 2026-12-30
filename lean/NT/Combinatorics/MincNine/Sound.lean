import NT.Combinatorics.MincNine.Pruning

namespace Minc
open Finset
open scoped BigOperators
set_option maxRecDepth 2048

def balance (rs : List Row) (j : I) : ℕ := (rs.map (fun r=>r.val j)).sum

theorem balance_cons (r : Row) (t : List Row) (j : I) :
    balance (r::t) j=r.val j+balance t j := rfl

theorem balance_append (p t : List Row) (j : I) :
    balance (p++t) j=balance p j+balance t j := by
  simp [balance]

theorem balance_all (R : I→Row) (h : Lines3 (Matrix.of fun i j=>(R i).val j)) (j : I) :
    balance (List.ofFn R) j=3 := by
  simpa only [balance,List.map_ofFn,List.sum_ofFn] using h.2 j

theorem row_val_le_balance {x : Row} {t : List Row} (h : x∈t) (j : I) :
    x.val j≤balance t j := by
  induction t with
  | nil => simp at h
  | cons r t ih =>
    rcases List.mem_cons.mp h with h|h
    · subst r
      rw [balance_cons]; omega
    · have hh := ih h
      rw [balance_cons]; omega

def Records (p : List Row) (g : Keys) : Prop :=
  ∀ a b,g a=g b → ∀ r∈p,r.val a=r.val b

theorem init_records : Records [] initKeys := by
  intro a b h r hr
  simp at hr

theorem update_records {p : List Row} {g : Keys} (h : Records p g) (r : Row) :
    Records (p++[r]) (updateKeys g r) := by
  intro a b he s hs
  change 4*g a+r.val a=4*g b+r.val b at he
  have ha := row_val_le r a
  have hb := row_val_le r b
  have hv : r.val a=r.val b := by omega
  have hg : g a=g b := by omega
  rcases List.mem_append.mp hs with hp|ht
  · exact h a b hg s hp
  · have hh : s=r := List.mem_singleton.mp ht
    exact hh.symm ▸ hv

def mat (R : I→Row) : Mat := Matrix.of fun i j=>(R i).val j

private theorem row_at {l : List Row} {R : I→Row} (h : l=List.ofFn R) (j : I)
    (hj : j.val<l.length) : l[j.val]'hj=R j := by
  apply Option.some.inj
  rw [←List.getElem?_eq_getElem hj,h,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem_ofFn]

private theorem prefix_at_index {R : I→Row} {p t : List Row}
    (ht : p++t=List.ofFn R) (j : I) (hj : j.val<p.length) : R j∈p := by
  apply List.mem_iff_getElem.mpr
  refine ⟨j.val,hj,?_⟩
  have he : (p++t)[j.val]'(by simp [hj]; omega)=p[j.val] := by
    rw [List.getElem_append_left hj]
  rw [row_at ht] at he
  exact he.symm

private theorem suffix_at_index {R : I→Row} {p t : List Row}
    (ht : p++t=List.ofFn R) {r : Row} (hr : r∈t) :
    ∃ j : I, p.length≤j.val ∧ R j=r := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hr
  have hs : p.length+t.length=9 := by
    rw [←List.length_append,ht,List.length_ofFn]
  let j : I := ⟨p.length+k,by omega⟩
  have hget : (p++t)[j.val]'(by simp [j]; omega)=t[k] := by
    rw [List.getElem_append_right (show p.length≤j.val by dsimp [j]; omega)]
    congr
    dsimp [j]
    omega
  rw [row_at ht] at hget
  exact ⟨j,by dsimp [j]; omega,hget.trans he⟩

private theorem fits_balance {t : List Row} {r : Row} (hr : r∈t)
    (h : ∀ j,balance t j≤3) : fits (pack (balance t)) r=true := by
  unfold fits digit
  have hd (j : I) : (pack (balance t)/4^j.val)%4=balance t j :=
    digit_packN (balance t) (fun j=>Nat.lt_succ_of_le (h j)) j
  simp only [hd,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨row_val_le_balance hr r.a,row_val_le_balance hr r.b⟩,row_val_le_balance hr r.c⟩

private theorem active_mem {r : Row} {t rs : List Row}
    (h : ∀ j,balance (r::t) j≤3) {x : Row} (h₁ : x∈r::t) (h₂ : x∈rs) :
    x ∈ coreRows t.length (pack (balance (r::t))) rs := by
  cases t with
  | nil =>
    have hx : x=r := List.mem_singleton.mp h₁
    subst x
    simp only [coreRows,List.length_nil,if_true,List.mem_filter,h₂,true_and,beq_iff_eq]
    have hz : balance [r]=r.val := by funext j; simp [balance]
    rw [hz,pack_row]
  | cons s ts =>
    simp only [coreRows,List.length_cons,Nat.succ_ne_zero,if_false,List.mem_filter,h₂,true_and]
    exact fits_balance h₁ h

theorem follows_search {R : I→Row} (hL : Lines3 (mat R)) (hC : Canonical (mat R)) :
    ∀ (t p : List Row) (g : Keys) (cand : List Row),
    p++t=List.ofFn R → Records p g → (∀ s∈t,s∈cand) →
    search t.length (pack (balance t)) g cand p=true →
    42≤count (List.ofFn R) 0 := by
  intro t
  induction t with
  | nil =>
    intro p g cand hp hrec hcand hs
    have he : p=List.ofFn R := by simpa using hp
    simpa [search,enough,he] using hs
  | cons r t ih =>
    intro p g cand hp hrec hcand hs
    have hpl : p.length+(r::t).length=9 := by
      rw [←List.length_append,hp,List.length_ofFn]
    let i : I := ⟨p.length,by
      simp only [List.length_cons] at hpl
      omega⟩
    have hi : R i=r := by
      have hfoo : (p++r::t)[i.val]'(by simp [i])=r := by
        rw [List.getElem_append_right (show p.length ≤ i.val from le_rfl)]
        simp [i]
      rw [row_at hp] at hfoo
      exact hfoo
    have hpref : PrefixOK (mat R) i g := by
      intro j hj a b h
      exact hrec a b h (R j) (prefix_at_index hp j hj)
    have hri : (mat R) i=r.val := congrArg Row.val hi
    have hb (j : I) : balance (r::t) j≤3 := by
      have hsum := balance_append p (r::t) j
      rw [hp,balance_all R hL] at hsum
      omega
    let active := coreRows t.length (pack (balance (r::t))) cand
    have hact (s : Row) (hs : s∈r::t) : s∈active :=
      active_mem hb hs (hcand s hs)
    have hopt : r∈active.filter (sortedInClasses g) :=
      List.mem_filter.mpr ⟨hact r (List.mem_cons_self), canonical_sorted_classes hC hpref hri⟩
    let next := active.filter (fun s=>decide (r.pack≤(normalize g s).pack))
    have hn (s : Row) (hst : s∈t) : s∈next := by
      refine List.mem_filter.mpr ⟨hact s (List.mem_cons_of_mem _ hst),decide_eq_true ?_⟩
      obtain ⟨j,hj,he⟩ := suffix_at_index (p:=p) hp (List.mem_cons_of_mem _ hst)
      exact canonical_normal_bound hC hj hpref hri (congrArg Row.val he)
    have hh := List.all_eq_true.mp (show (active.filter (sortedInClasses g)).all
      (fun s=>search t.length (pack (balance (r::t))-s.pack) (updateKeys g s)
        (active.filter fun x=>decide (s.pack≤(normalize g x).pack)) (p++[s]))=true from hs) r hopt
    have hpack : pack (balance (r::t))-r.pack=pack (balance t) := by
      have he : balance (r::t)=fun j=>r.val j+balance t j := rfl
      rw [he,pack_add,pack_row,Nat.add_sub_cancel_left]
    rw [hpack] at hh
    exact ih (p++[r]) (updateKeys g r) next (by simpa [List.append_assoc] using hp)
      (update_records hrec r) hn hh

end Minc
