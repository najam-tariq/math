module

public import Bridge.PairedAtlas

@[expose] public section

/-! A disjoint 58/60 pair in the Fischer 24' case forces two 29-point
orbits. A 23-cycle on such an orbit forces two factors of five in the
index-60 subgroup, although its order has only one. -/
namespace HS.AlmostSimple
noncomputable section
namespace PairSieve
open Function


open Equiv MulAction

variable {G : Type} [Group G] [Finite G]
variable {X : Type} [Finite X] [MulAction G X] [IsPretransitive G X]

omit [Finite G] in
theorem orbit_twenty_nine (K : Subgroup G) (hk : K.index = 60)
    (hx : Nat.card X = 58) (h : ¬ IsPretransitive K X) (x : X) :
    Nat.card (orbit K x) = 29 := by
  have hs : (stabilizer K x).map K.subtype ≤ stabilizer G x := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz
  have hm := Subgroup.index_dvd_of_le hs
  rw [Subgroup.index_map_subtype, hk,index_stabilizer,index_stabilizer,
    orbit_eq_univ G,Set.ncard_univ,hx] at hm
  have ho : orbit K x ≠ Set.univ :=
    fun he => h ((isPretransitive_iff_orbit_eq_univ x).mpr he)
  have ht := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr ho)
  rw [Set.ncard_univ,hx] at ht
  have hpos : 0 < (orbit K x).ncard := by
    rw [← Nat.card_coe_set_eq]
    letI : Nonempty (orbit K x) := ⟨⟨x,mem_orbit_self x⟩⟩
    exact Nat.card_pos
  rw [Nat.card_coe_set_eq]
  omega

#print axioms orbit_twenty_nine

omit [Finite G] in
theorem factor_twenty_five (K : Subgroup G) (hk : K.index = 60)
    (hx : Nat.card X = 58) (h : ¬ IsPretransitive K X)
    (x : X) (z : K) (hz : orderOf z = 23) (hm : z • x ≠ x) :
    25 ∣ Nat.card K := by
  classical
  let O := ↥(orbit K x)
  letI := Fintype.ofFinite O
  have ho : Nat.card O = 29 := orbit_twenty_nine K hk hx h x
  let ρ := MulAction.toPermHom K O
  have hn : ρ z ≠ 1 := by
    intro he
    exact hm (congrArg (fun a : Perm O => (a (⟨x,mem_orbit_self x⟩ : O)).val) he)
  have hd := orderOf_map_dvd ρ z
  rw [hz] at hd
  have h23 := ((show Nat.Prime 23 by decide).eq_one_or_self_of_dvd _ hd).resolve_left
    (fun e => hn (orderOf_eq_one_iff.mp e))
  have h23' : 23 ∣ Nat.card ρ.range := by
    rw [← h23]
    exact ρ.range.orderOf_dvd_natCard ⟨z,rfl⟩
  letI : IsPreprimitive K O := IsPreprimitive.of_prime_card (by rw [ho]; decide)
  let f : O →ₑ[ρ.rangeRestrict] O := ⟨id,fun _ _ => rfl⟩
  letI : IsPreprimitive ρ.range O := IsPreprimitive.of_surjective (f:=f) Function.surjective_id
  have hd' := prime_cycle_divisibility ρ.range (show Nat.Prime 23 by decide)
    h23' (by rw [ho]; decide) (by rw [ho]; decide)
  rw [ho] at hd'
  exact (show 25 ∣ (29:ℕ).descFactorial (29-23+1) by decide).trans
    (hd'.trans (Subgroup.card_dvd_of_surjective ρ.rangeRestrict_surjective))

#print axioms factor_twenty_five

theorem moved_by_23 (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hq : N.index ∣ 2) (H : Subgroup G) (hh : H.index = 58)
    (z : G) (hz : orderOf z = 23) :
    ∃ x : G ⧸ H, z • x ≠ x := by
  have hm : z ∈ N := by
    apply (QuotientGroup.eq_one_iff z).mp
    apply orderOf_eq_one_iff.mp
    have hd := orderOf_map_dvd (QuotientGroup.mk' N) z
    rw [hz] at hd
    have he := (orderOf_dvd_natCard (QuotientGroup.mk' N z)).trans hq
    exact Nat.dvd_one.mp (Nat.dvd_gcd hd he)
  let ρ := MulAction.toPermHom G (G ⧸ H)
  let f := ρ.comp N.subtype
  have hk : f.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h|h
    · exact h
    have hle : N ≤ H := by
      intro a ha
      have hu : (⟨a,ha⟩ : N) ∈ f.ker := h.symm ▸ Subgroup.mem_top _
      have hv : a ∈ H.normalCore := by rw [Subgroup.normalCore_eq_ker]; exact hu
      exact H.normalCore_le hv
    have := Subgroup.index_antitone hle
    have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hq
    omega
  by_contra! h
  have hv : (⟨z,hm⟩ : N) ∈ f.ker := MonoidHom.mem_ker.mpr (Equiv.ext h)
  rw [hk,Subgroup.mem_bot] at hv
  have he : z = 1 := congrArg Subtype.val hv
  rw [he,orderOf_one] at hz
  contradiction

omit [Finite G] in
theorem intersection_58_60 (H K : Subgroup G) (h : IsPretransitive K (G ⧸ H))
    (g k : G) : ∃ x : G, g⁻¹*x ∈ H ∧ k⁻¹*x ∈ K := by
  obtain ⟨t,ht⟩ := MulAction.exists_smul_eq K ((1:G) : G ⧸ H) ((k⁻¹*g:G) : G ⧸ H)
  change (((t:G)*1 : G) : G ⧸ H) = _ at ht
  rw [mul_one] at ht
  refine ⟨k*(t:G),?_,by simp⟩
  simpa [mul_assoc] using QuotientGroup.eq.mp ht.symm

#print axioms moved_by_23
#print axioms intersection_58_60


theorem noPair_Fi24 (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hs : Nat.card N = AtlasRow.Fi24.size) (hq : Nat.card (G ⧸ N) ∣ 2) : noPair G := by
  intro H K hh hk
  apply intersection_58_60
  have he : K.index * Nat.card K = AtlasRow.Fi24.size * N.index :=
    K.index_mul_card.trans (by rw [← hs,N.card_mul_index])
  rw [hk] at he
  have hd : 23 ∣ Nat.card K := by
    apply (show Nat.Coprime 23 60 by decide).dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_left (by decide) _
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=K) 23 hd
  have hy : orderOf (z:G) = 23 := (orderOf_injective K.subtype K.subtype_injective z).trans hz
  obtain ⟨x,hx⟩ := moved_by_23 N hq H hh z hy
  by_contra ht
  have hn : 25 ∣ Nat.card K := factor_twenty_five K hk (show Nat.card (G ⧸ H) = 58 from hh) ht x z hz hx
  have hD : 60 * 25 ∣ AtlasRow.Fi24.size * 2 := by
    apply (Nat.mul_dvd_mul_left 60 hn).trans
    rw [he]
    exact Nat.mul_dvd_mul_left _ hq
  exact (by decide : ¬ 60 * 25 ∣ AtlasRow.Fi24.size * 2) hD

theorem fischer24_extension (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hs : Nat.card N = AtlasRow.Fi24.size) (hq : Nat.card (G ⧸ N) ∣ 2) :
    CosetIndexRepetition G := by
  let e : (⊤ : Subgroup N) ≃* N := Subgroup.topEquiv
  letI : IsSimpleGroup (⊤ : Subgroup N) := e.isSimpleGroup
  refine extension N .Fi24 hs hq verifiedFi24.1 verifiedFi24.2 ?_
    (fun _ => noPair_Fi24 N hs hq)
  intro _
  apply noPair_Fi24 (⊤ : Subgroup N) ((Nat.card_congr e.toEquiv).trans hs)
  change (⊤ : Subgroup N).index ∣ 2
  rw [Subgroup.index_top]; exact one_dvd _

#print axioms noPair_Fi24
#print axioms fischer24_extension

end PairSieve
end

end HS.AlmostSimple
