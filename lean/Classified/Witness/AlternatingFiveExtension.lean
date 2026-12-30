module

public import Witness.AlternatingFiveOuter
public import Witness.ClassicalSweep

@[expose] public section

open Equiv
open scoped BigOperators
namespace HS.AlmostSimple

/-- Strict mass bound for the actual partition, from a finite envelope of
the orders of its proper subgroups. -/
theorem partition_repetition_of_order_envelope {G : Type} [Group G] [Finite G]
    {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
    (A : Finset ℕ) (hBounds : ∀ i, H i ≠ ⊤ → Nat.card (H i) ∈ A)
    (hSum : A.sum id < Nat.card G) :
    ∃ i j, i ≠ j ∧ (H i).index = (H j).index := by
  classical
  by_contra! hNo
  have hI : Function.Injective (fun i => (H i).index) :=
    fun i j h => by
      by_contra hne
      exact hNo i j hne h
  obtain ⟨s,hSub,hTotal,hPick⟩ := proper_part_orders H g hp hn hI
  have hs : s ⊆ A := by
    intro m hm
    obtain ⟨i,hi⟩ := hPick m hm
    rw [← hi]
    apply hBounds i
    intro he
    rw [he,Subgroup.card_top] at hi
    exact (Finset.mem_erase.mp (hSub hm)).1 hi.symm
  have hb : s.sum id ≤ A.sum id := Finset.sum_le_sum_of_subset hs
  rw [hTotal] at hb
  exact (not_lt_of_ge hb) hSum

theorem cosetIndexRepetition_of_simple_card_sixty (G : Type) [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 60) : CosetIndexRepetition G := by
  intro n hn H g hp
  apply partition_repetition_of_order_envelope hn H g hp alternatingFiveProperOrders
    (fun i => alternatingFive_order_cover hG (H i))
  rw [hG]
  decide +kernel

theorem subgroup_card_eq_row_mul_cell_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    Nat.card H = row N H * Nat.card (H.subgroupOf N) := by
  have hc : cell N H * Nat.card (H.subgroupOf N) = Nat.card N :=
    (H.subgroupOf N).index_mul_card
  apply Nat.eq_of_mul_eq_mul_right (cell_pos N H)
  calc
    Nat.card H * cell N H = row N H * Nat.card N := card_mul_cell N H
    _ = row N H * (cell N H * Nat.card (H.subgroupOf N)) := by rw [hc]
    _ = _ := by ac_rfl

theorem subgroup_eq_socle_of_index_two_sixty {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] (hN : Nat.card N = 60)
    (hQ : Nat.card (G ⧸ N) = 2) (H : Subgroup G) (hH : H.index = 2) : H=N := by
  have hNidx : N.index = 2 := hQ
  have hG := N.index_mul_card
  rw [hNidx,hN] at hG
  have hCard := H.index_mul_card
  rw [hH, ← hG] at hCard
  have hInter : H.subgroupOf N = ⊤ := by
    by_contra hne
    have hA := simple_proper_order_le_twelve hN (H.subgroupOf N) hne
    have hd := row_dvd N H
    rw [hQ] at hd
    have hRow : row N H ≤ 2 := Nat.le_of_dvd (by decide) hd
    have h := subgroup_card_eq_row_mul_cell_card N H
    have hBound : row N H * Nat.card (H.subgroupOf N) ≤ 2*12 := Nat.mul_le_mul hRow hA
    omega
  have hIncl : N ≤ H := Subgroup.subgroupOf_eq_top.mp hInter
  have hr := Subgroup.relIndex_mul_index hIncl
  rw [hH,hNidx] at hr
  have hr1 : N.relIndex H = 1 := by omega
  exact le_antisymm (Subgroup.relIndex_eq_one.mp hr1) hIncl

/-- The two possible projection sizes can yield overlapping subgroup
orders. Count any overlap just once: this is why the sharper bound is 95. -/
def alternatingFiveExtensionOrders : Finset ℕ :=
  alternatingFiveProperOrders ∪ alternatingFiveProperOrders.image (2 * ·)

theorem alternatingFiveExtensionOrders_sum : alternatingFiveExtensionOrders.sum id = 95 := by
  decide +kernel

theorem order_envelope_for_index_ne_two_sixty {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] (hN : Nat.card N = 60)
    (hQ : Nat.card (G ⧸ N) = 2) (H : Subgroup G) (hH : H ≠ ⊤) (hne : H.index ≠ 2) :
    Nat.card H ∈ alternatingFiveExtensionOrders := by
  have hNidx : N.index = 2 := hQ
  have hInter : H.subgroupOf N ≠ ⊤ := by
    intro he
    have hIncl : N ≤ H := Subgroup.subgroupOf_eq_top.mp he
    have hi : H.index ∣ 2 := hNidx ▸ Subgroup.index_dvd_of_le hIncl
    rcases (Nat.dvd_prime Nat.prime_two).mp hi with he | he
    · exact hH (Subgroup.index_eq_one.mp he)
    · exact hne he
  have hA := alternatingFive_order_cover hN (H.subgroupOf N) hInter
  have hd := row_dvd N H
  rw [hQ] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with he | he
  · rw [subgroup_card_eq_row_mul_cell_card N H,he, one_mul, alternatingFiveExtensionOrders]
    exact Finset.mem_union.mpr (Or.inl hA)
  · rw [subgroup_card_eq_row_mul_cell_card N H,he, alternatingFiveExtensionOrders]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem (2 * ·) hA))

theorem repetition_of_index_two_two_part {G : Type} [Group G] [Finite G]
    (H : Fin 2 → Subgroup G) (g : Fin 2 → G)
    (hp : ∀ x : G, ∃! i : Fin 2, (g i)⁻¹*x ∈ H i)
    (i : Fin 2) (hi : (H i).index = 2) :
    ∃ k j, k≠j ∧ (H k).index = (H j).index := by
  classical
  letI := Fintype.ofFinite G
  have hm := sum_card_parts H g hp
  rw [Fin.sum_univ_two] at hm
  have h0 := (H 0).index_mul_card
  have h1 := (H 1).index_mul_card
  have hp0 : 0 < Nat.card (H 0) := Nat.card_pos
  have hp1 : 0 < Nat.card (H 1) := Nat.card_pos
  have he : (H 0).index = (H 1).index := by
    fin_cases i
    · have he0 : (H 0).index = 2 := hi
      rw [he0] at h0
      have hh : Nat.card (H 0) = Nat.card (H 1) := by omega
      rw [hh] at h0
      exact he0.trans (Nat.eq_of_mul_eq_mul_right hp1 (h1.trans h0.symm)).symm
    · have he1 : (H 1).index = 2 := hi
      rw [he1] at h1
      have hh : Nat.card (H 1) = Nat.card (H 0) := by omega
      rw [hh] at h1
      exact (Nat.eq_of_mul_eq_mul_right hp0 (h0.trans h1.symm)).trans he1.symm
  exact ⟨0,1,by decide,he⟩

theorem repetition_of_index_two_part_general {G : Type} [Group G] [Finite G]
    {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
    (i : Fin n) (hi : (H i).index = 2) (hRep : CosetIndexRepetition (H i)) :
    ∃ k j, k≠j ∧ (H k).index = (H j).index := by
  rcases n with _|n
  · omega
  by_cases h2 : 2 ≤ n
  · exact repetition_of_index_two_part H g hp h2 i hi hRep
  · have hh : n=1 := by omega
    subst n
    exact repetition_of_index_two_two_part H g hp i hi

/-- A normal simple subgroup of order 60 with index dividing two suffices
for repetition. The index-two branch uses the actual partition and does
not assume the coarse normal-extension mass test. -/
theorem extension_of_simple_sixty {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] (hN : Nat.card N = 60)
    (hDiv : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G := by
  classical
  have hnHS := cosetIndexRepetition_of_simple_card_sixty N hN
  rcases (Nat.dvd_prime Nat.prime_two).mp hDiv with h | h
  · exact extension_of_quotient_dvd_one N (h ▸ dvd_rfl) hnHS
  · have hG := N.index_mul_card
    have hNidx : N.index = 2 := h
    rw [hNidx,hN] at hG
    intro n hn H g hp
    by_cases h2 : ∃ i, (H i).index = 2
    · obtain ⟨i,hi⟩ := h2
      have he := subgroup_eq_socle_of_index_two_sixty N hN h (H i) hi
      exact repetition_of_index_two_part_general hn H g hp i hi (he.symm ▸ hnHS)
    · apply partition_repetition_of_order_envelope hn H g hp alternatingFiveExtensionOrders
        (fun i hProper => order_envelope_for_index_ne_two_sixty N hN h (H i) hProper
          (fun hi => h2 ⟨i,hi⟩))
      rw [alternatingFiveExtensionOrders_sum,← hG]
      decide

theorem alternatingFive_extension_of_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* A5)
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    CosetIndexRepetition G := by
  letI : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  letI : IsSimpleGroup N := e.isSimpleGroup
  have hN := (Nat.card_congr e.toEquiv).trans alternatingFive_card
  have hDiv := quotient_card_dvd_outer N hC
  rw [Nat.card_congr (outerAutCongr e).toEquiv,a5OuterAut_card] at hDiv
  exact extension_of_simple_sixty N hN hDiv

theorem symmetricFive_cosetIndexRepetition : CosetIndexRepetition (Perm (Fin 5)) :=
  alternatingFive_extension_of_socle A5 (MulEquiv.refl A5) a5_centralizer_in_five

#print axioms partition_repetition_of_order_envelope
#print axioms cosetIndexRepetition_of_simple_card_sixty
#print axioms extension_of_simple_sixty
#print axioms alternatingFive_extension_of_socle
#print axioms symmetricFive_cosetIndexRepetition

end HS.AlmostSimple
