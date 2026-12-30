import NT.GroupTheory.CosetPartitions.RadiusOne

namespace HS.Fibres

open scoped BigOperators

variable {G I : Type*} [Group G]

theorem cell_rebase {H : Subgroup G} {a x : G} (hx : x ∈ cell H a) :
    cell H a = cell H x := by
  ext y
  change a⁻¹ * y ∈ H ↔ x⁻¹ * y ∈ H
  have h : a⁻¹ * y = (a⁻¹ * x) * (x⁻¹ * y) := by group
  rw [h, H.mul_mem_cancel_left hx]

theorem intersection_eq_cell {H K : Subgroup G} {a b x : G}
    (hx : x ∈ cell H a ∩ cell K b) :
    cell H a ∩ cell K b = cell (H ⊓ K) x := by
  rw [cell_rebase hx.1, cell_rebase hx.2]
  rfl

theorem intersection_order_dvd {H K : Subgroup G} [Finite G] {a b : G}
    (hne : (cell H a ∩ cell K b).Nonempty) :
    (cell H a ∩ cell K b).ncard ∣ Nat.card H ∧
    (cell H a ∩ cell K b).ncard ∣ Nat.card K := by
  obtain ⟨x, hx⟩ := hne
  rw [intersection_eq_cell hx, cell_card]
  exact ⟨Subgroup.card_dvd_of_le inf_le_left, Subgroup.card_dvd_of_le inf_le_right⟩

def shift (H : Subgroup G) (t : G) : Subgroup G :=
  H.comap (MulAut.conj t).toMonoidHom

theorem shift_card (H : Subgroup G) (t : G) : Nat.card (shift H t) = Nat.card H := by
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨MulAut.conj t x.1, x.2⟩
    invFun := fun x => ⟨(MulAut.conj t).symm x.1, by
      change MulAut.conj t ((MulAut.conj t).symm x.1) ∈ H
      exact ((MulAut.conj t).apply_symm_apply x.1).symm ▸ x.2⟩
    left_inv := fun x => Subtype.ext ((MulAut.conj t).symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext ((MulAut.conj t).apply_symm_apply x.1)
  }

theorem shifted_cell (H : Subgroup G) (a t : G) :
    cell (shift H t) (a*t) = {x | x*t⁻¹ ∈ cell H a} := by
  ext x
  change (MulAut.conj t) ((a*t)⁻¹*x) ∈ H ↔ a⁻¹*(x*t⁻¹) ∈ H
  simp [MulAut.conj_apply, mul_assoc]

/-- In a finite group, each left coset of an index-three subgroup
meets each left coset of an index-two subgroup. -/
theorem index_two_three_cells_meet [Finite G] (U V : Subgroup G)
    (hu : U.index = 2) (hv : V.index = 3) (a b : G) :
    (cell U a ∩ cell V b).Nonempty := by
  letI := Subgroup.normal_of_index_eq_two hu
  let π := QuotientGroup.mk' U
  have hq : Nat.card (G ⧸ U) = 2 := hu
  have hn : ¬ V ≤ U := fun h => by
    have hd := Subgroup.index_dvd_of_le h
    rw [hu, hv] at hd
    norm_num at hd
  have hm : V.map π ≠ ⊥ := by
    intro he
    apply hn
    intro x hx
    have him : π x ∈ V.map π := ⟨x, hx, rfl⟩
    rw [he, Subgroup.mem_bot] at him
    exact (QuotientGroup.eq_one_iff x).1 him
  have ht : V.map π = ⊤ := by
    have hd := (V.map π).card_subgroup_dvd_card
    rw [hq] at hd
    obtain ⟨k, hk, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 1)).mp (by simpa using hd)
    interval_cases k
    · exact (hm ((V.map π).eq_bot_iff_card.mpr (by simpa using hc))).elim
    · exact Subgroup.eq_top_of_card_eq _ (hc.trans (by simpa using hq.symm))
  have hx : π a ∈ cell (V.map π) (π b) := by rw [ht]; exact Subgroup.mem_top _
  obtain ⟨x, hxq, hxv⟩ := (fibreCell_nonempty π V b (π a)).mpr hx
  exact ⟨x, QuotientGroup.eq.mp hxq.symm, hxv⟩

/-- Reparametrizing a left coset by its subgroup takes each nonempty
piece of an intersection to an actual left coset within that subgroup. -/
theorem intersection_in_cell_coordinates {H K : Subgroup G} {a b x : G}
    (hx : x ∈ cell H a ∩ cell K b) :
    let v : H := ⟨a⁻¹*x, hx.1⟩
    ∀ y : H, y ∈ cell (K.subgroupOf H) v ↔ a*y.1 ∈ cell K b := by
  dsimp only
  intro y
  change (a⁻¹*x)⁻¹*y.1 ∈ K ↔ a*y.1 ∈ cell K b
  have he : (a⁻¹*x)⁻¹*y.1 = x⁻¹*(a*y.1) := by simp [mul_assoc]
  rw [he]
  change a*y.1 ∈ cell K x ↔ a*y.1 ∈ cell K b
  rw [← cell_rebase hx.2]

theorem intersection_order_index_mul [Finite G] {H K : Subgroup G} {a b : G}
    (hne : (cell H a ∩ cell K b).Nonempty) :
    (cell H a ∩ cell K b).ncard * (K.subgroupOf H).index = Nat.card H := by
  obtain ⟨x, hx⟩ := hne
  rw [intersection_eq_cell hx, cell_card, inf_comm,
    ← Subgroup.subgroupOf_map_subtype K H, Subgroup.card_map_of_injective H.subtype_injective]
  exact (K.subgroupOf H).card_mul_index

/-- In a single left coset, disjoint nonempty pieces of other left
cosets cannot occupy one half and one third of the first coset. -/
theorem no_disjoint_half_third [Finite G] {H K L : Subgroup G} {a b c : G}
    (hd : Disjoint (cell K b) (cell L c))
    (hS : 0 < Nat.card H)
    (h2 : 2 * (cell H a ∩ cell K b).ncard = Nat.card H)
    (h3 : 3 * (cell H a ∩ cell L c).ncard = Nat.card H) : False := by
  have hp2 : 0 < (cell H a ∩ cell K b).ncard := by omega
  have hp3 : 0 < (cell H a ∩ cell L c).ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp2
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp3
  let u : H := ⟨a⁻¹*x, hx.1⟩
  let v : H := ⟨a⁻¹*y, hy.1⟩
  have hi2 : (K.subgroupOf H).index = 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp2
    rw [intersection_order_index_mul ⟨x, hx⟩, mul_comm, h2]
  have hi3 : (L.subgroupOf H).index = 3 := by
    apply Nat.eq_of_mul_eq_mul_left hp3
    rw [intersection_order_index_mul ⟨y, hy⟩, mul_comm, h3]
  obtain ⟨z, hzu, hzv⟩ := index_two_three_cells_meet _ _ hi2 hi3 u v
  exact Set.disjoint_left.mp hd ((intersection_in_cell_coordinates hx z).1 hzu)
    ((intersection_in_cell_coordinates hy z).1 hzv)

#print axioms no_disjoint_half_third

end HS.Fibres
