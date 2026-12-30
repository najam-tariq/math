module

public import Witness.PrimitiveScreen

@[expose] public section

/-! Keep the gaps between possible primitive degrees, rather than
relaxing the whole list to one lower endpoint. -/
namespace HS.AlmostSimple

noncomputable section
open Function


structure IndexData where
  order : ℕ
  primes : List ℕ
  cutoff : ℕ
  factors : List (ℕ × ℕ)
  floor : ℕ
  gaps : List ℕ
  depth : ℕ

namespace IndexData

def omission (r : IndexData) (m d : ℕ) : Bool :=
  decide (d < m ∨ Nat.Coprime m d ∨ d ∈ r.gaps)

def valid (r : IndexData) : Prop :=
  1 < r.floor ∧
  verifiesTail (r.order*2) r.cutoff r.factors = true ∧
  (∀ k ∈ List.range r.floor, ¬ possibleMaximal r.order k r.primes) ∧
  (∀ d ∈ r.gaps, ∀ k ∈ List.range (d+1), k ∣ d → ¬ possibleMaximal r.order k r.primes) ∧
  ∀ m ∈ List.range r.cutoff, r.floor ≤ m → m ∣ r.order*2 → m ∉ r.gaps →
    factorSigma r.factors < r.order*2 + prefixTotal (r.order*2) (r.omission m) r.depth

instance (r : IndexData) : Decidable r.valid := by unfold valid; infer_instance

def admits (r : IndexData) (m : ℕ) : Prop := r.floor ≤ m ∧ m ∉ r.gaps

theorem admits_index (r : IndexData) (hr : r.valid)
    {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hs : Nat.card S = r.order) {H : Subgroup S} (hH : H ≠ ⊤)
    {n : ℕ} (hn : 0 < n) (hd : H.index ∣ n) : r.admits n := by
  classical
  letI := Fintype.ofFinite (Subgroup S)
  refine ⟨(floor_of_maximal hs hr.2.2.1 H hH).trans (Nat.le_of_dvd hn hd),?_⟩
  intro hg
  obtain ⟨K,hK,hHK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have hd' := (Subgroup.index_dvd_of_le hHK).trans hd
  exact hr.2.2.2.1 _ hg K.index (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd')))
    hd' (hs ▸ possible_of_maximal _ K hK)

#print axioms admits_index
theorem admissible_partition (r : IndexData) (hr : r.valid)
    {G : Type} [Group G] [Finite G] {n : ℕ} (hn : 2 ≤ n)
    (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x, ∃! i, (g i)⁻¹*x ∈ H i)
    (hdiv : Nat.card G ∣ r.order*2) (had : ∀ i, r.admits (H i).index) :
    ∃ i j, i ≠ j ∧ (H i).index = (H j).index := by
  classical
  obtain ⟨hs,hf,hlarge⟩ := of_decide_eq_true hr.2.1
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => (H j).index)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  let m := (H i).index
  have hm : 1 < m := hr.1.trans_le (had i).1
  have hd j := (H j).index_dvd_card.trans hdiv
  by_contra! h
  have hinj : Injective (fun j => (H j).index) := fun u v he => by_contra fun ne => h u v ne he
  by_cases ht : m < r.cutoff
  · have hb := hr.2.2.2.2 m (List.mem_range.mpr ht) (had i).1 (hd i) (had i).2
    refine no_excluded_sum hf hs hb _ hd ?_ (scaled_sum H g hp hdiv) hinj
    intro j
    have hle : m ≤ (H j).index := hi _ (Finset.mem_univ j)
    have hc : ¬ Nat.Coprime m (H j).index := by
      intro hcop
      by_cases he : i = j
      · subst j
        have hh : m = 1 := by simpa [m,Nat.Coprime] using hcop
        exact hm.ne' hh
      obtain ⟨x,h1,h2⟩ := cosets_intersect_of_coprime_indices (H i) (H j) hcop (g i) (g j)
      exact partition_disjoint_mem H g hp he h1 h2
    simp [omission,not_lt_of_ge hle,hc,(had j).2]
  · have hb : excluded (r.order*2) r.cutoff (forbidden m) =
        excluded (r.order*2) r.cutoff (fun _ => true) := by
      ext d
      by_cases hd' : d < r.cutoff
      · simp [excluded,forbidden,hd',hd'.trans_le (le_of_not_gt ht)]
      · simp [excluded,hd']
    have he : screens (r.order*2) m r.cutoff r.factors := by
      unfold screens
      rw [←prefix_exact,removed,hb]
      rw [←prefix_exact] at hlarge
      exact hlarge
    refine no_sieved_sum hf hs he _ hd ?_ (scaled_sum H g hp hdiv) hinj
    intro j
    refine ⟨hi _ (Finset.mem_univ j),?_⟩
    intro hc
    by_cases h' : i=j
    · subst j
      exact hm.ne' (by simpa [m,Nat.Coprime] using hc)
    obtain ⟨x,h1,h2⟩ := cosets_intersect_of_coprime_indices (H i) (H j) hc (g i) (g j)
    exact partition_disjoint_mem H g hp h' h1 h2

#print axioms admissible_partition

theorem extension (r : IndexData) (hr : r.valid)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hs : Nat.card N = r.order) (hq : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G := by
  have hN : CosetIndexRepetition N := by
    intro n hn H g h
    exact r.admissible_partition hr hn H g h (by rw [hs]; exact dvd_mul_right _ _)
      (fun i => r.admits_index hr hs (part_is_proper hn H g h i)
        (Subgroup.index_ne_zero_of_finite (H:=H i)).bot_lt dvd_rfl)
  intro n hn H g h
  by_cases hw : ∃ i, N ≤ H i
  · obtain ⟨i,hi⟩ := hw
    have h1 := Subgroup.one_lt_index_of_ne_top (part_is_proper hn H g h i)
    have h2 : N.index ≤ 2 := Nat.le_of_dvd (by decide) hq
    have h3 := Subgroup.index_antitone hi
    have he : N = H i := hi.eq_of_not_lt fun hlt => by
      have := Subgroup.index_strictAnti hlt
      omega
    exact repetition_of_index_two_part_general hn H g h i (by omega) (he ▸ hN)
  push Not at hw
  apply r.admissible_partition hr hn H g h
  · rw [←N.card_mul_index,hs]
    exact Nat.mul_dvd_mul_left _ hq
  intro i
  have hproper : (H i).subgroupOf N ≠ ⊤ := fun he =>
    hw i ((cell_eq_one N _).mp (Subgroup.index_eq_one.mpr he))
  apply r.admits_index hr hs hproper (Subgroup.index_ne_zero_of_finite (H:=H i)).bot_lt
  have hi := row_dvd N (H i)
  obtain ⟨c,hc⟩ := hi
  have eq := row_mul_index N (H i)
  rw [hc,mul_left_comm] at eq
  exact dvd_of_mul_right_eq c (Nat.eq_of_mul_eq_mul_left (row_pos N (H i)) eq.symm)

#print axioms extension

def rudvalis : IndexData :=
  ⟨AtlasRow.Ru.size,[13,29],33,AtlasRow.Ru.doubledFactors,29,[32],92⟩
def conwayThree : IndexData :=
  ⟨AtlasRow.Co3.size,[11,23],41,AtlasRow.Co3.doubledFactors,23,
   [27,28,30,32,33,35,36,40],116⟩
def conwayTwo : IndexData :=
  ⟨AtlasRow.Co2.size,[11,23],41,AtlasRow.Co2.doubledFactors,23,
   [27,28,30,32,33,35,36,40],116⟩
def gTwoFour : IndexData :=
  ⟨251596800,[13],26,[(2,13),(3,3),(5,2),(7,1),(13,1)],16,[18,20,21,24,25],36⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem gap_valid : ∀ r ∈ [rudvalis,conwayThree,conwayTwo,gTwoFour], valid r := by
  decide +kernel

#print axioms gap_valid

end IndexData
end

end HS.AlmostSimple
