module

public import Witness.AlternatingSixGroups

@[expose] public section

open Equiv

namespace HS.AlmostSimple

abbrev A6 := alternatingGroup (Fin 6)

def genFive : A6 :=
  ⟨cycleFiveSix,Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

def genTwo : A6 :=
  ⟨swap 2 3 * swap 4 5,Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

def evalA6Word : List Char → A6
  | [] => 1
  | a :: w => (if a = 'a' then genFive else genTwo) * evalA6Word w

def a6GeneratorWords : List String := [
    "", "a", "b", "aa", "ab", "ba", "aaa", "aab", "aba",
    "baa", "bab", "aaaa", "aaab", "aaba", "abaa", "abab", "baaa", "baab",
    "baba", "aaaab", "aaaba", "aabaa", "aabab", "abaaa", "abaab", "ababa", "baaaa",
    "baaab", "baaba", "babaa", "babab", "aaaaba", "aaabaa", "aaabab", "aabaaa", "aabaab",
    "aababa", "abaaaa", "abaaab", "abaaba", "ababaa", "ababab", "baaaab", "baaaba", "baabaa",
    "baabab", "babaaa", "babaab", "bababa", "aaaabaa", "aaaabab", "aaabaaa", "aaabaab", "aaababa",
    "aabaaaa", "aabaaab", "aabaaba", "aababaa", "aababab", "abaaaab", "abaaaba"
  ]

def a6WordPermutations : Finset (Perm (Fin 6)) :=
  (a6GeneratorWords.map (fun w => ((evalA6Word w.toList : A6) : Perm (Fin 6)))).toFinset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem a6WordPermutations_card : a6WordPermutations.card = 61 := by decide +kernel

theorem a6Generators_generate :
    Subgroup.closure ({genFive,genTwo} : Set A6) = ⊤ := by
  let K := Subgroup.closure ({genFive,genTwo} : Set A6)
  change K = ⊤
  have ha : genFive ∈ K := Subgroup.subset_closure (by simp)
  have hb : genTwo ∈ K := Subgroup.subset_closure (by simp)
  have hw (w : List Char) : evalA6Word w ∈ K := by
    induction w with
    | nil => exact K.one_mem
    | cons x w ih =>
      rw [evalA6Word]
      exact K.mul_mem (by split <;> assumption) ih
  have hT (g : a6WordPermutations) : ∃ k : K, ((k : A6) : Perm (Fin 6)) = g := by
    have hg : (g : Perm (Fin 6)) ∈
        (a6GeneratorWords.map (fun w => ((evalA6Word w.toList : A6) : Perm (Fin 6)))).toFinset :=
      g.property
    obtain ⟨w,_,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact ⟨⟨evalA6Word w.toList,hw _⟩,he⟩
  have hInj : Function.Injective (fun g : a6WordPermutations => (hT g).choose) := by
    intro a b he
    apply Subtype.ext
    exact (hT a).choose_spec.symm.trans
      ((congrArg (fun k : K => ((k : A6) : Perm (Fin 6))) he).trans (hT b).choose_spec)
  have hcard := Nat.card_le_card_of_injective (fun g : a6WordPermutations => (hT g).choose) hInj
  have hTcard : Nat.card a6WordPermutations = 61 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,a6WordPermutations_card]
  rw [hTcard] at hcard
  by_contra hne
  letI : IsSimpleGroup A6 := alternatingSix_isSimpleGroup
  have hIdx := index_ge_six_of_simple_card_360 alternatingSix_card_actual K hne
  have hm := Nat.mul_le_mul hcard hIdx
  rw [K.card_mul_index, alternatingSix_card_actual] at hm
  norm_num at hm

#print axioms a6Generators_generate

end HS.AlmostSimple
