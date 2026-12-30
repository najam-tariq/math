module
public import Bridge.GFIndex

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted HS.AlmostSimple.PairSieve
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem matched {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {s a : ℕ} (hs : Nat.card N = s) (hq : Nat.card (G ⧸ N) ∣ 2)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → a ≤ H.index)
    {fs L : List Edge} (ht : factorValue fs = s*2 ∧ (∀ pe ∈ fs, pe.1.Prime) ∧
      PairSieve.check (s*2) a false fs L) : CosetIndexRepetition G := by
  obtain ⟨he,hf,hv⟩ := ht
  have hd : Nat.card G ∣ s*2 := by
    rw [← hs,← N.card_mul_index]
    exact Nat.mul_dvd_mul_left _ hq
  have hN : false = true → noPair N := by simp
  have hG : false = true → noPair G := by simp
  have hn' : CosetIndexRepetition N := by
    intro n hn H g hp
    exact partition H g hp (dvd_of_mul_right_eq 2 (by rw [hs]))
      (fun i => hm _ (part_is_proper hn H g hp i)) hf he hv hN
  intro n hn H g hp
  by_cases hw : ∃ i, N ≤ H i
  · obtain ⟨i,hi⟩ := hw
    have h1 := Subgroup.one_lt_index_of_ne_top (part_is_proper hn H g hp i)
    have h2 : N.index ≤ 2 := Nat.le_of_dvd (by decide) hq
    have h3 := Subgroup.index_antitone hi
    have heq : N = H i := hi.eq_of_not_lt fun hlt => by
      have := Subgroup.index_strictAnti hlt
      omega
    exact repetition_of_index_two_part_general hn H g hp i (by omega) (heq ▸ hn')
  push Not at hw
  apply partition H g hp hd _ hf he hv hG
  intro i
  apply (cell_cutoff N hm _ (hw i)).trans
  apply Nat.le_of_mul_le_mul_left _ (row_pos N (H i))
  rw [row_mul_index,mul_comm _ (cell N (H i))]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (row_dvd N (H i)))


@[expose] def f42Factors : List Edge := [(2,25),(3,6),(5,2),(7,2),(13,1),(17,1)]
@[expose] def f42Matching : List Edge :=
  [(32,35),(34,39),(36,49),(40,51),(42,65),(45,52),(48,85),
   (50,63),(54,91),(56,75),(60,119),(64,81),(68,105)]
theorem f42_cert : factorValue f42Factors = groupOrder (2^1) .f4 * 2 ∧
    (∀ pe ∈ f42Factors, pe.1.Prime) ∧
    PairSieve.check (groupOrder (2^1) .f4 * 2) 32 false f42Factors f42Matching := by
  decide +kernel

theorem f4_two {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hc : ∀ g : G, (∀ b : N, Commute g (b:G)) → g = 1)
    (h : Actual N .f4 2 1) : CosetIndexRepetition G :=
  matched N (parameters h).2 ((quotient_card_dvd_outer N hc).trans (outer_bound h))
    (f4_basic h) f42_cert

#print axioms matched
#print axioms f42_cert
#print axioms f4_two
end HS.Classified
