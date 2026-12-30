import NT.Combinatorics.MincNine.MatchSets
import NT.Combinatorics.MincNine.PackDigits

namespace Minc
open Finset
open scoped BigOperators

def powerCounts : List (ℕ×ℕ×ℕ) → ℕ → ℕ
  | [], m => 32768 ^ m
  | (a,b,c)::s,m =>
    (if available m a then powerCounts s (m+a) else 0) +
    (if available m b then powerCounts s (m+b) else 0) +
    (if available m c then powerCounts s (m+c) else 0)

theorem powerCounts_eq (rs : List Row) (s : Finset I) :
    powerCounts (rs.map weights) (bits s)=tallyPow 32768 ((matchSets rs s).map bits) := by
  induction rs generalizing s with
  | nil => simp [powerCounts,tallyPow,matchSets]
  | cons r rs ih =>
    simp only [List.map_cons,weights,powerCounts,matchSets,tokens,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_append,tallyPow,List.sum_append]
    have go (j : I) :
        (if available (bits s) (2^j.val)
          then powerCounts (rs.map weights) (bits s+2^j.val) else 0) =
        (((if j∈s then [] else matchSets rs (insert j s)).map bits).map (32768^·)).sum := by
      simp only [notMem_available,decide_eq_true_eq]
      by_cases hj : j∈s
      · simp [hj]
      · simp [hj,←bits_insert hj,ih,tallyPow]
    rw [go,go,go,add_assoc]

def compMasks (p q : List Row) : List ℕ :=
  ((matchSets p ∅).map bits).flatMap fun s=>((matchSets q ∅).map bits).map (s+·)

theorem compMasks_lt (p q : List Row) :
    ∀ x∈compMasks p q,x<1023 := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨s,_,he⟩ := List.mem_map.mp ha
  obtain ⟨b,hb,heq⟩ := List.mem_map.mp hx
  obtain ⟨t,_,he'⟩ := List.mem_map.mp hb
  have h₁ := bits_le s
  have h₂ := bits_le t
  omega

theorem compMasks_length (p q : List Row) (h : p.length+q.length=9) :
    (compMasks p q).length < 32768 := by
  unfold compMasks
  simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
  have h₁ := matchSets_length p ∅
  have h₂ := matchSets_length q ∅
  exact lt_of_le_of_lt (Nat.mul_le_mul h₁ h₂)
    (by rw [←pow_add,h]; decide)

theorem compMasks_count (p q : List Row) (h : p.length+q.length=9) :
    (compMasks p q).count 511 = (matchSets (p++q) ∅).length := by
  unfold compMasks
  simp only [List.count_flatMap,List.map_map,Function.comp_def,matchSets_append,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have hre : matchSets q s=
      ((matchSets q ∅).filter (fun u=>decide (Disjoint s u))).map (s∪·) := by
    simpa using matchSets_restrict q (s:=s) (t:=(∅ : Finset I)) (by simp)
  rw [List.count_eq_countP,List.countP_map,hre,List.length_map]
  simp only [union_empty,List.countP_eq_length_filter,Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  change (bits s+bits t==511)=decide (Disjoint s t)
  have h₁ := matchSets_card hs
  have h₂ := matchSets_card ht
  have he : s.card+t.card=9 := by simpa only [card_empty,zero_add,h₁,h₂] using h
  by_cases hd : Disjoint s t
  · simp [hd,(bits_full_iff he).2 hd]
  · have hne : bits s+bits t≠511 := fun hh=>hd ((bits_full_iff he).1 hh)
    simp [hd,hne]

/-- Pack the two partial matching enumerations into base-32768
integers. The product digit at 511 counts the complements; total
path count below 32768 rules out any carries into that digit. -/
def countPacked (rs : List Row) : ℕ :=
  let ws := rs.map weights
  (powerCounts (ws.take 4) 0*powerCounts (ws.drop 4) 0) / (32768^511) % 32768

theorem countPacked_eq (rs : List Row) (hr : rs.length=9) :
    countPacked rs=count rs 0 := by
  let p:=rs.take 4
  let q:=rs.drop 4
  have hpq : p++q=rs := List.take_append_drop _ _
  have hl : p.length+q.length=9 := by rw [←List.length_append,hpq,hr]
  have hzero : bits (∅ : Finset I)=0 := by simp [bits]
  change (powerCounts ((rs.map weights).take 4) 0*
      powerCounts ((rs.map weights).drop 4) 0) / 32768^511 % 32768=count rs 0
  rw [←List.map_take,←List.map_drop,←hzero, powerCounts_eq, powerCounts_eq,
    tallyPow_mul]
  change (tallyPow 32768 (compMasks p q)/32768^511)%32768=count rs (bits ∅)
  rw [show (tallyPow 32768 (compMasks p q)/32768^511)%32768 =
      (compMasks p q).count 511 from
    tallyPow_digit (by norm_num) (compMasks p q) (compMasks_lt p q) (compMasks_length p q hl)
      (⟨511,by decide⟩ : Fin 1023)]
  rw [compMasks_count _ _ hl,hpq,←count_matchSets,countArithmetic_eq]

end Minc
