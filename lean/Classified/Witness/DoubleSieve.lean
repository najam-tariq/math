module

public import Witness.IndexSieve
public import Witness.AlternatingFiveExtension

@[expose] public section

/-! Apply the same index sieve to a group and to a possible normal
subgroup of index two. A whole coset is treated in the other fibre. -/
namespace HS.AlmostSimple

noncomputable section
open Function

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem part_is_proper {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x, ∃! i, (g i)⁻¹*x ∈ H i) (i : Fin n) : H i ≠ ⊤ := by
  let j : Fin n := ⟨if i.val = 0 then 1 else 0,by split <;> omega⟩
  have hij : j ≠ i := by
    intro h
    have he := congrArg Fin.val h
    dsimp [j] at he
    split at he <;> omega
  intro h
  exact partition_disjoint_mem H g hp hij (x:=g j) (by simp) (by rw [h]; exact Subgroup.mem_top _)

theorem double_sieve (N : Subgroup G) [N.Normal] {D a : ℕ}
    (ht : Nat.card (G ⧸ N) ∣ 2) (hd : D = Nat.card N * 2)
    (ha : 1 < a) (hm : ∀ H : Subgroup N, H ≠ ⊤ → a ≤ H.index)
    {fs : List (ℕ × ℕ)} (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = D)
    (cover : ∀ m : ℕ, a ≤ m → m ∣ D → ∃ k, screens D m k fs) :
    CosetIndexRepetition G := by
  have hN : CosetIndexRepetition N := by
    intro n hn H g h
    exact sieved_partition H g h hn (dvd_of_mul_right_eq 2 hd.symm) ha
      (fun i => hm _ (part_is_proper hn H g h i)) hf hs cover
  have hD : Nat.card G ∣ D := by
    rw [hd,← N.card_mul_index]
    exact Nat.mul_dvd_mul_left _ ht
  intro n hn H g h
  by_cases hw : ∃ i, N ≤ H i
  · obtain ⟨i,hi⟩ := hw
    have h1 := Subgroup.one_lt_index_of_ne_top (part_is_proper hn H g h i)
    have h2 : N.index ≤ 2 := Nat.le_of_dvd (by decide) ht
    have h3 := Subgroup.index_antitone hi
    have he : N = H i := hi.eq_of_not_lt fun hlt => by
      have := Subgroup.index_strictAnti hlt
      omega
    exact repetition_of_index_two_part_general hn H g h i (by omega) (he ▸ hN)
  push Not at hw
  apply sieved_partition H g h hn hD ha _ hf hs cover
  intro i
  have hc := cell_cutoff N hm _ (hw i)
  apply hc.trans
  apply Nat.le_of_mul_le_mul_left _ (row_pos N (H i))
  rw [row_mul_index,mul_comm _ (cell N (H i))]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (row_dvd N (H i)))

#print axioms double_sieve
theorem AtlasRow.sieves_large (r : AtlasRow) {m : ℕ} (hm : r.cutoff ≤ m) :
    screens (r.size*2) m r.cutoff r.doubledFactors := by
  have h : excluded (r.size*2) r.cutoff (forbidden m) =
      excluded (r.size*2) r.cutoff (fun _ => true) := by
    ext d
    by_cases hd : d < r.cutoff
    · simp [excluded,forbidden,hd,hd.trans_le hm]
    · simp [excluded,hd]
  have hq := (of_decide_eq_true r.arithmetic).2.2
  unfold screens
  rw [←prefix_exact,removed,h]
  rw [←prefix_exact] at hq
  exact hq

#print axioms AtlasRow.sieves_large

end

end HS.AlmostSimple
