module

public import Witness.SmallQuotients

@[expose] public section

namespace HS.AlmostSimple

/-- Two left cosets whose subgroups have coprime indices must meet. -/
theorem cosets_intersect_of_coprime_indices {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (h : H.index.Coprime K.index) (a b : G) :
    ∃ x : G, a⁻¹*x ∈ H ∧ b⁻¹*x ∈ K := by
  let D := H ⊓ K
  let f (q : G ⧸ D) : (G ⧸ H) × (G ⧸ K) :=
    (Subgroup.quotientMapOfLE inf_le_left q, Subgroup.quotientMapOfLE inf_le_right q)
  have hInj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro x y he
    apply QuotientGroup.eq.mpr
    exact ⟨QuotientGroup.eq.mp (congrArg Prod.fst he),QuotientGroup.eq.mp (congrArg Prod.snd he)⟩
  have hDiv : H.index*K.index ∣ D.index :=
    h.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
  have hCard : Nat.card ((G ⧸ H) × (G ⧸ K)) ≤ Nat.card (G ⧸ D) := by
    rw [Nat.card_prod]
    exact Nat.le_of_dvd Nat.card_pos hDiv
  obtain ⟨q,hq⟩ := (hInj.bijective_of_nat_card_le hCard).2
    (QuotientGroup.mk a,QuotientGroup.mk b)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨x,QuotientGroup.eq.mp (congrArg Prod.fst hq.symm),QuotientGroup.eq.mp (congrArg Prod.snd hq.symm)⟩

/-- Restrict a partition to the other coset of an index-two part. It
becomes an actual coset partition of that part's subgroup. -/
theorem repetition_of_index_two_part {G : Type} [Group G] [Finite G] {n : ℕ}
    (H : Fin (n+1) → Subgroup G) (g : Fin (n+1) → G)
    (hp : ∀ x : G, ∃! i : Fin (n+1), (g i)⁻¹*x ∈ H i)
    (hn : 2 ≤ n) (i : Fin (n+1)) (hi : (H i).index = 2)
    (hRep : CosetIndexRepetition (H i)) :
    ∃ j k : Fin (n+1), j ≠ k ∧ (H j).index = (H k).index := by
  let K (j : Fin n) : Subgroup (H i) := (H (i.succAbove j)).subgroupOf (H i)
  have hLe (j : Fin n) : H (i.succAbove j) ≤ H i :=
    member_subgroup_le_of_index_two H g hp (i.ne_succAbove j) hi
  let a : G := g (i.succAbove ⟨0,by omega⟩)
  have ha : (g i)⁻¹*a ∉ H i := by
    change (g i)⁻¹*g (i.succAbove ⟨0,by omega⟩) ∉ H i
    let j := i.succAbove (⟨0,by omega⟩ : Fin n)
    exact partition_disjoint_mem H g hp (i.succAbove_ne (⟨0,by omega⟩ : Fin n))
      (x := g j) (by simp [j])
  have ha' : ∀ j : Fin n, a⁻¹*g (i.succAbove j) ∈ H i := by
    intro j
    have hb : (g i)⁻¹*g (i.succAbove j) ∉ H i :=
      partition_disjoint_mem H g hp (i.succAbove_ne j) (x := g (i.succAbove j)) (by simp)
    simpa [mul_assoc] using index_two_outside_difference (H i) hi ha hb
  let u (j : Fin n) : H i := ⟨a⁻¹*g (i.succAbove j),ha' j⟩
  have hp' (x : H i) : ∃! j : Fin n, (u j)⁻¹*x ∈ K j := by
    have hOutside : (g i)⁻¹*(a*x) ∉ H i := by
      intro hx
      exact ha (by simpa [← mul_assoc] using (H i).mul_mem hx ((H i).inv_mem x.property))
    obtain ⟨j,hj,hu⟩ := hp (a*x)
    have hne : j ≠ i := by rintro rfl; exact hOutside hj
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    have hmem (j : Fin n) :
        (u j)⁻¹*x ∈ K j ↔ (g (i.succAbove j))⁻¹*(a*x) ∈ H (i.succAbove j) := by
      change ((a⁻¹*g (i.succAbove j))⁻¹*(x:G)) ∈ H (i.succAbove j) ↔ _
      rw [mul_inv_rev,inv_inv,mul_assoc]
    refine ⟨k,(hmem k).mpr hj,fun y hy => ?_⟩
    exact Fin.succAbove_right_injective (hu _ ((hmem y).mp hy))
  obtain ⟨j,k,hne,hidx⟩ := hRep n hn K u hp'
  refine ⟨i.succAbove j,i.succAbove k,fun he => hne (Fin.succAbove_right_injective he),?_⟩
  have hj := Subgroup.relIndex_mul_index (hLe j)
  have hk := Subgroup.relIndex_mul_index (hLe k)
  change (K j).index * (H i).index = (H (i.succAbove j)).index at hj
  change (K k).index * (H i).index = (H (i.succAbove k)).index at hk
  rw [← hj,← hk,hidx]

theorem cosetIndexRepetition_order_twentyfour {G : Type} [Group G] [Finite G]
    (hSize : Nat.card G = 24) : CosetIndexRepetition G := by
  classical
  intro n hn H g hp
  cases n with
  | zero => omega
  | succ n =>
    by_contra! hnorep
    have hInj : Function.Injective (fun i => (H i).index) :=
      fun i j he => by_contra fun hne => hnorep i j hne he
    obtain ⟨s,hs,hm,hPick⟩ := proper_part_orders H g hp hn hInj
    rw [hSize] at hs hm
    have he : ((Nat.divisors 24).erase 24).powerset.filter (fun d => d.sum id = 24) =
      {{4,8,12},{1,3,8,12},{2,4,6,12},{1,2,3,6,12},{1,2,3,4,6,8}} := by
      decide +kernel
    have hs' : s ∈ ((Nat.divisors 24).erase 24).powerset.filter (fun d => d.sum id = 24) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hm⟩
    rw [he,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,
      Finset.mem_singleton] at hs'
    have hsmall (h12 : 12 ∈ s) (hCard : 3 ≤ s.card) : False := by
      let pick (k : s) : Fin (n+1) := Classical.choose (hPick k k.property)
      have hPickVal (k : s) : Nat.card (H (pick k)) = k :=
        Classical.choose_spec (hPick k k.property)
      have hi : Function.Injective pick := fun a b hh =>
        Subtype.ext ((hPickVal a).symm.trans (hh ▸ hPickVal b))
      have hc : s.card ≤ n+1 := by simpa using Nat.card_le_card_of_injective pick hi
      obtain ⟨i,hi'⟩ := hPick 12 h12
      have hf := (H i).index_mul_card
      rw [hi',hSize] at hf
      obtain ⟨j,k,hne,hjk⟩ := repetition_of_index_two_part H g hp (by omega) i
        (by omega : (H i).index = 2) (cosetIndexRepetition_order_twelve hi')
      exact hnorep j k hne hjk
    have hcross (h8 : 8 ∈ s) {m : ℕ} (hm : m ∈ s) (hh : m = 3 ∨ m = 12) : False := by
      obtain ⟨i,hi⟩ := hPick 8 h8
      obtain ⟨j,hj⟩ := hPick m hm
      have hne : i ≠ j := by rintro rfl; omega
      have hI := (H i).index_mul_card
      have hJ := (H j).index_mul_card
      rw [hi,hSize] at hI
      rw [hj,hSize] at hJ
      have hI' : (H i).index = 3 := by omega
      have hCop : (H i).index.Coprime (H j).index := by
        rcases hh with rfl | rfl
        · rw [hI',show (H j).index = 8 by omega]; decide
        · rw [hI',show (H j).index = 2 by omega]; decide
      obtain ⟨x,hx,hy⟩ := cosets_intersect_of_coprime_indices (H i) (H j) hCop (g i) (g j)
      exact partition_disjoint_mem H g hp hne hx hy
    rcases hs' with hs' | hs' | hs' | hs' | hs'
    · exact hcross (hs'.symm ▸ (by decide : 8 ∈ ({4,8,12} : Finset ℕ)))
        (hs'.symm ▸ (by decide : 12 ∈ ({4,8,12} : Finset ℕ))) (.inr rfl)
    · exact hcross (hs'.symm ▸ (by decide : 8 ∈ ({1,3,8,12} : Finset ℕ)))
        (hs'.symm ▸ (by decide : 3 ∈ ({1,3,8,12} : Finset ℕ))) (.inl rfl)
    · exact hsmall (hs'.symm ▸ (by decide : 12 ∈ ({2,4,6,12} : Finset ℕ)))
        (hs'.symm ▸ (by decide : 3 ≤ ({2,4,6,12} : Finset ℕ).card))
    · exact hsmall (hs'.symm ▸ (by decide : 12 ∈ ({1,2,3,6,12} : Finset ℕ)))
        (hs'.symm ▸ (by decide : 3 ≤ ({1,2,3,6,12} : Finset ℕ).card))
    · exact hcross (hs'.symm ▸ (by decide : 8 ∈ ({1,2,3,4,6,8} : Finset ℕ)))
        (hs'.symm ▸ (by decide : 3 ∈ ({1,2,3,4,6,8} : Finset ℕ))) (.inl rfl)

theorem cosetIndexRepetition_of_card_dvd_twentyfour {G : Type} [Group G] [Finite G]
    (h : Nat.card G ∣ 24) : CosetIndexRepetition G := by
  let a := Nat.card G
  have ha : a ∈ (24:ℕ).divisors := Nat.mem_divisors.mpr ⟨h,by decide⟩
  have hex : ((24:ℕ).divisors.filter (fun d => ¬(d ∣ 12 ∨ d ∣ 8))) = {24} := by decide +kernel
  by_cases h' : a ∣ 12 ∨ a ∣ 8
  · obtain h' | h' := h'
    · exact cosetIndexRepetition_of_card_dvd_twelve h'
    · exact cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 3) h'
  · have hh : a ∈ (24:ℕ).divisors.filter (fun d => ¬(d ∣ 12 ∨ d ∣ 8)) :=
      Finset.mem_filter.mpr ⟨ha,h'⟩
    rw [hex,Finset.mem_singleton] at hh
    exact cosetIndexRepetition_order_twentyfour hh

#print axioms cosets_intersect_of_coprime_indices
#print axioms repetition_of_index_two_part
#print axioms cosetIndexRepetition_order_twentyfour
#print axioms cosetIndexRepetition_of_card_dvd_twentyfour

end HS.AlmostSimple
