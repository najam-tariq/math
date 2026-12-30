module

public import Witness.PrimePowerQuotient

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple
noncomputable section

/-- The two points outside an index-two subgroup lie in the same coset.
This uses the two-coset property, without normality as a separate input. -/
theorem index_two_outside_difference {G : Type*} [Group G] (H : Subgroup G)
    (hH : H.index = 2) {x y : G} (hx : x ∉ H) (hy : y ∉ H) :
    x⁻¹ * y ∈ H := by
  obtain ⟨a,_,ha⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hH
  have hx' : a*x ∈ H := (ha x).resolve_right hx
  have hy' : a*y ∈ H := (ha y).resolve_right hy
  simpa [mul_assoc] using H.mul_mem (H.inv_mem hx') hy'

/-- A coset disjoint from an index-two coset uses a subgroup contained
in the index-two subgroup. -/
theorem subgroup_le_of_disjoint_index_two {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.index = 2) {a b : G}
    (hDisj : ∀ x : G, b⁻¹*x ∈ K → a⁻¹*x ∉ H) : K ≤ H := by
  intro x hx
  have hb := hDisj b (by simp)
  have hbx := hDisj (b*x) (by simpa [← mul_assoc] using hx)
  simpa [mul_assoc] using index_two_outside_difference H hH hb hbx

section Counts
variable {G : Type} [Group G] [Finite G] {n : ℕ}
    (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
include hp

omit [Finite G] in
theorem partition_disjoint_mem {i j : Fin n} (hij : i ≠ j) {x : G}
    (hi : (g i)⁻¹*x ∈ H i) : (g j)⁻¹*x ∉ H j := by
  intro hj
  obtain ⟨k,_,h⟩ := hp x
  exact hij ((h i hi).trans (h j hj).symm)

omit [Finite G] in
theorem member_subgroup_le_of_index_two {i j : Fin n} (hij : i ≠ j)
    (hi : (H i).index=2) : H j ≤ H i :=
  subgroup_le_of_disjoint_index_two hi (fun _ hx => partition_disjoint_mem H g hp hij.symm hx)

theorem proper_part_orders (hn : 2 ≤ n) (hInj : Function.Injective fun i => (H i).index) :
    ∃ s : Finset ℕ, s ⊆ (Nat.card G).divisors.erase (Nat.card G) ∧
      s.sum id = Nat.card G ∧ ∀ m ∈ s, ∃ i, Nat.card (H i)=m := by
  classical
  letI := Fintype.ofFinite G
  let i0 : Fin n := ⟨0,by omega⟩
  let i1 : Fin n := ⟨1,by omega⟩
  have h01 : i0 ≠ i1 := fun h => zero_ne_one (congrArg Fin.val h)
  have hTop (i : Fin n) : H i ≠ ⊤ := by
    intro he
    obtain ⟨j,hj⟩ : ∃ j : Fin n, j ≠ i := if h : i0=i then ⟨i1,by rwa [← h, ne_comm]⟩ else ⟨i0,h⟩
    have hh : (g i)⁻¹*g j ∈ H i := he ▸ Subgroup.mem_top _
    exact partition_disjoint_mem H g hp hj.symm hh (by simp)
  have hCard : Function.Injective (fun i => Nat.card (H i)) := by
    intro i j he
    change Nat.card (H i) = Nat.card (H j) at he
    apply hInj
    have hi := (H i).index_mul_card
    rw [he] at hi
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hi.trans (H j).index_mul_card.symm)
  let s : Finset ℕ := Finset.univ.image (fun i : Fin n => Nat.card (H i))
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_erase.mpr ⟨fun h => hTop i ((H i).eq_top_of_card_eq h),
      Nat.mem_divisors.mpr ⟨(H i).card_subgroup_dvd_card,Nat.card_pos.ne'⟩⟩
  · dsimp [s]
    rw [Finset.sum_image hCard.injOn]
    exact sum_card_parts H g hp
  · intro m hm
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hm
    exact ⟨i,he⟩

/-- Apply the two-coset argument a second time in the complement of a
first index-two part. This excludes subgroup sizes 6, 3 and 2 in a
distinct-order partition of a group of order twelve. -/
theorem nested_two_impossible (hSize : Nat.card G=12)
    {i j k : Fin n} (h6 : Nat.card (H i)=6) (h3 : Nat.card (H j)=3)
    (h2 : Nat.card (H k)=2) : False := by
  have hne1 : i ≠ j := by intro h; subst j; omega
  have hne2 : i ≠ k := by intro h; subst k; omega
  have hne3 : j ≠ k := by intro h; subst k; omega
  have hi : (H i).index=2 := by
    have h := (H i).index_mul_card
    rw [h6,hSize] at h
    omega
  have hji := member_subgroup_le_of_index_two H g hp hne1 hi
  have hki := member_subgroup_le_of_index_two H g hp hne2 hi
  have hgj := partition_disjoint_mem H g hp hne1.symm (x := g j) (by simp)
  have hgk := partition_disjoint_mem H g hp hne2.symm (x := g k) (by simp)
  have htrans : (g j)⁻¹*g k ∈ H i := by
    simpa [mul_assoc] using index_two_outside_difference (H i) hi hgj hgk
  let a : H i := ⟨(g j)⁻¹*g k,htrans⟩
  let J := (H j).subgroupOf (H i)
  let K := (H k).subgroupOf (H i)
  have hJ : Nat.card J=3 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hji).toEquiv).trans h3
  have hK : Nat.card K=2 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hki).toEquiv).trans h2
  have hI : J.index=2 := by
    have h := J.index_mul_card
    rw [hJ,h6] at h
    omega
  have hDisj (x : H i) (hx : a⁻¹*x ∈ K) : (1 : H i)⁻¹*x ∉ J := by
    have hkx : (g k)⁻¹*(g j*(x:G)) ∈ H k := by
      change (((g j)⁻¹*g k)⁻¹*(x:G)) ∈ H k at hx
      simpa [mul_assoc] using hx
    intro hxj
    have hjx : (g j)⁻¹*(g j*(x:G)) ∈ H j := by
      change ((1:G)⁻¹*(x:G)) ∈ H j at hxj
      simpa [mul_assoc] using hxj
    exact partition_disjoint_mem H g hp hne3 hjx hkx
  have hD := Subgroup.card_dvd_of_le (subgroup_le_of_disjoint_index_two hI hDisj)
  rw [hK,hJ] at hD
  omega

end Counts

theorem cosetIndexRepetition_order_six {G : Type} [Group G] [Finite G] (hSize : Nat.card G=6) :
    CosetIndexRepetition G := by
  classical
  intro n hn H g hp
  by_contra! hnorep
  have hInj : Function.Injective (fun i => (H i).index) :=
    fun i j h => by_contra fun hne => hnorep i j hne h
  obtain ⟨s,hs,hm,hPick⟩ := proper_part_orders H g hp hn hInj
  rw [hSize] at hs hm
  have he : ((Nat.divisors 6).erase 6).powerset.filter (fun d => d.sum id=6) = {{1,2,3}} := by
    decide +kernel
  have hm' : s ∈ ((Nat.divisors 6).erase 6).powerset.filter (fun d => d.sum id=6) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hm⟩
  rw [he,Finset.mem_singleton] at hm'
  have h2 : 2∈s := hm'.symm ▸ (by decide : (2:ℕ)∈({1,2,3}:Finset ℕ))
  have h3 : 3∈s := hm'.symm ▸ (by decide : (3:ℕ)∈({1,2,3}:Finset ℕ))
  obtain ⟨i,hi⟩ := hPick 3 h3
  obtain ⟨j,hj⟩ := hPick 2 h2
  have hne : i≠j := by intro h; subst j; omega
  have hI : (H i).index=2 := by
    have h := (H i).index_mul_card
    rw [hi,hSize] at h
    omega
  have hD := Subgroup.card_dvd_of_le (member_subgroup_le_of_index_two H g hp hne hI)
  rw [hj,hi] at hD
  omega

theorem cosetIndexRepetition_order_twelve {G : Type} [Group G] [Finite G] (hSize : Nat.card G=12) :
    CosetIndexRepetition G := by
  classical
  intro n hn H g hp
  by_contra! hnorep
  have hInj : Function.Injective (fun i => (H i).index) :=
    fun i j h => by_contra fun hne => hnorep i j hne h
  obtain ⟨s,hs,hm,hPick⟩ := proper_part_orders H g hp hn hInj
  rw [hSize] at hs hm
  have he : ((Nat.divisors 12).erase 12).powerset.filter (fun d => d.sum id=12) =
      {{2,4,6},{1,2,3,6}} := by decide +kernel
  have hm' : s ∈ ((Nat.divisors 12).erase 12).powerset.filter (fun d => d.sum id=12) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hm⟩
  rw [he,Finset.mem_insert,Finset.mem_singleton] at hm'
  rcases hm' with rfl|rfl
  · obtain ⟨i,hi⟩ := hPick 6 (by decide)
    obtain ⟨j,hj⟩ := hPick 4 (by decide)
    have hne : i≠j := by intro h; subst j; omega
    have hI : (H i).index=2 := by
      have h := (H i).index_mul_card
      rw [hi,hSize] at h
      omega
    have hD := Subgroup.card_dvd_of_le (member_subgroup_le_of_index_two H g hp hne hI)
    rw [hj,hi] at hD
    omega
  · obtain ⟨i,h6⟩ := hPick 6 (by decide)
    obtain ⟨j,h3⟩ := hPick 3 (by decide)
    obtain ⟨k,h2⟩ := hPick 2 (by decide)
    exact nested_two_impossible H g hp hSize h6 h3 h2

/-- Covers the remaining quotient order permitted by the PSL₃(4) table,
without using the general theorem for solvable groups. -/
theorem cosetIndexRepetition_of_card_dvd_twelve {G : Type} [Group G] [Finite G]
    (h : Nat.card G ∣ 12) : CosetIndexRepetition G := by
  let a := Nat.card G
  have ha : a ∈ (12:ℕ).divisors := Nat.mem_divisors.mpr ⟨h,by decide⟩
  have ha' : (12:ℕ).divisors = {1,2,3,4,6,12} := by decide
  rw [ha',Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,
    Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with he|he|he|he|he|he
  · exact prime_power_cosetIndexRepetition Nat.prime_two (k := 0) he
  · exact prime_power_cosetIndexRepetition Nat.prime_two (k := 1) he
  · exact prime_power_cosetIndexRepetition Nat.prime_three (k := 1) he
  · exact prime_power_cosetIndexRepetition Nat.prime_two (k := 2) he
  · exact cosetIndexRepetition_order_six he
  · exact cosetIndexRepetition_order_twelve he

#print axioms subgroup_le_of_disjoint_index_two
#print axioms cosetIndexRepetition_order_six
#print axioms cosetIndexRepetition_order_twelve
#print axioms cosetIndexRepetition_of_card_dvd_twelve

end
end HS.AlmostSimple
