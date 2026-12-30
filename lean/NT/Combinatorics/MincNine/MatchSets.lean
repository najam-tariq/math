import NT.Combinatorics.MincNine.Cached

namespace Minc
open Finset
open scoped BigOperators

def bits (s : Finset I) : ℕ := ∑ j∈s,2^j.val

theorem bits_test (s : Finset I) (i : I) :
    (bits s).testBit i.val=decide (i∈s) := by
  induction s using Finset.induction_on generalizing i with
  | empty => simp [bits]
  | @insert j t hj ih =>
    have ha : available (bits t) (2^j.val)=true := by
      rw [available_eq]
      simp [allowed,ih j,hj]
    rw [bits,Finset.sum_insert hj,show (∑ j∈t,2^j.val)=bits t from rfl,
      Nat.add_comm (2^j.val),add_eq_reserve (bits t) j ha]
    simp [reserve,Nat.testBit_or,Nat.testBit_two_pow,ih i,Fin.val_inj,eq_comm,Bool.or_comm]

theorem notMem_available (s : Finset I) (i : I) :
    available (bits s) (2^i.val)=decide (i∉s) := by
  rw [available_eq]
  simp [allowed,bits_test]

theorem bits_insert {s : Finset I} {i : I} (h : i∉s) :
    bits (insert i s)=bits s+2^i.val := by
  rw [bits,Finset.sum_insert h,add_comm]
  rfl

theorem bits_union {s t : Finset I} (h : Disjoint s t) :
    bits (s∪t)=bits s+bits t := by
  unfold bits
  exact Finset.sum_union h

theorem bits_injective : Function.Injective bits := by
  intro s t h
  ext i
  have he := congrArg (fun m : ℕ => m.testBit i.val) h
  simpa [bits_test] using he

theorem bits_univ : bits (univ : Finset I)=511 := by
  simp [bits,Fin.sum_univ_succ]

theorem bits_le (s : Finset I) : bits s≤511 := by
  rw [←bits_univ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _=>Nat.zero_le _)

theorem bits_full_iff {s t : Finset I} (hc : s.card+t.card=9) :
    bits s+bits t=511 ↔ Disjoint s t := by
  constructor
  · intro h
    have hd : Disjoint s (univ\s) := Finset.disjoint_sdiff
    have hu : s∪(univ\s)=univ := by ext i; simp [or_not]
    have points : bits s+bits t=bits s+bits (univ\s) := by
      rw [←bits_union hd,hu,bits_univ,h]
    have ht : t=univ\s := bits_injective (Nat.add_left_cancel points)
    exact ht ▸ hd
  · intro h
    have hu : s∪t=univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simpa [Finset.card_union_of_disjoint h] using hc.ge
    rw [←bits_union h,hu,bits_univ]

def tokens (r : Row) : List I := [r.a,r.b,r.c]

def matchSets : List Row → Finset I → List (Finset I)
  | [], s => [s]
  | r::rs,s =>
    (tokens r).flatMap fun j=>if j∈s then [] else matchSets rs (insert j s)

theorem matchSets_sup {rs : List Row} {s t : Finset I} (h : t∈matchSets rs s) :
    s⊆t := by
  induction rs generalizing s t with
  | nil =>
    have he : t=s := by simpa [matchSets] using h
    simp [he]
  | cons r rs ih =>
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    by_cases he : j∈s
    · simp [he] at hj
    · simp only [he,if_false] at hj
      exact (subset_insert j s).trans (ih hj)

theorem matchSets_card {rs : List Row} {s t : Finset I} (h : t∈matchSets rs s) :
    t.card=s.card+rs.length := by
  induction rs generalizing s t with
  | nil =>
    have he : t=s := by simpa [matchSets] using h
    simp [he]
  | cons r rs ih =>
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    by_cases he : j∈s
    · simp [he] at hj
    · simp only [he,if_false] at hj
      rw [ih hj,card_insert_of_notMem he]
      simp only [List.length_cons]
      omega

theorem matchSets_restrict (rs : List Row) {s t : Finset I} (h : Disjoint s t) :
    matchSets rs (s∪t) =
      ((matchSets rs t).filter (fun u=>decide (Disjoint s u))).map (s∪·) := by
  induction rs generalizing t with
  | nil => simp [matchSets,h]
  | cons r rs ih =>
    simp only [matchSets,List.filter_flatMap,List.map_flatMap]
    refine congrArg ((tokens r).flatMap) ?_
    funext j
    by_cases hj : j∈t
    · simp [hj]
    · by_cases hs : j∈s
      · simp only [mem_union,hs,hj,true_or,if_true,if_false]
        have hh : (matchSets rs (insert j t)).filter
            (fun u=>decide (Disjoint s u))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro u hu
          simp only [decide_eq_true_eq]
          intro hd
          exact (Finset.disjoint_left.mp hd hs)
            ((matchSets_sup hu) (mem_insert_self j t))
        rw [hh,List.map_nil]
      · simp only [mem_union,hs,hj,false_or,if_false]
        have hd : Disjoint s (insert j t) := Finset.disjoint_insert_right.mpr ⟨hs,h⟩
        rw [←ih hd]
        congr 1
        ext x
        simp [or_left_comm]

theorem matchSets_append (p q : List Row) (s : Finset I) :
    matchSets (p++q) s=(matchSets p s).flatMap (matchSets q) := by
  induction p generalizing s with
  | nil => simp [matchSets]
  | cons r p ih =>
    simp only [matchSets,List.cons_append,List.flatMap_assoc]
    refine congrArg ((tokens r).flatMap) ?_
    funext j
    by_cases hj : j∈s <;> simp [hj,ih]

theorem count_matchSets (rs : List Row) (s : Finset I) :
    countArithmetic (rs.map weights) (bits s)=(matchSets rs s).length := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,weights,countArithmetic,matchSets,tokens,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_append]
    have go (j : I) :
        (if available (bits s) (2^j.val)
          then countArithmetic (rs.map weights) (bits s+2^j.val) else 0) =
        (if j∈s then [] else matchSets rs (insert j s)).length := by
      simp only [notMem_available,decide_eq_true_eq]
      by_cases hj : j∈s
      · simp [hj]
      · simp [hj,←bits_insert hj,ih]
    rw [go,go,go]
    omega

theorem matchSets_length (rs : List Row) (s : Finset I) :
    (matchSets rs s).length≤3^rs.length := by
  induction rs generalizing s with
  | nil => simp [matchSets]
  | cons r rs ih =>
    simp only [matchSets,tokens,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
    have go (j : I) : (if j∈s then [] else matchSets rs (insert j s)).length≤3^rs.length := by
      by_cases hj : j∈s <;> simp [hj,ih]
    rw [List.length_cons,pow_succ]
    have h₁ := go r.a
    have h₂ := go r.b
    have h₃ := go r.c
    omega

end Minc
