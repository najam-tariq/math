module

public import Witness.SimpleOrder168
public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section

/-! Divisibility forced by a primitive coset action of a finite simple
group. Uses Jordan's multiple primitivity criterion from Mathlib. -/
namespace HS.AlmostSimple

noncomputable section
open Function

open Equiv MulAction

theorem transitive_card_dvd (G X : Type) [Group G] [Finite G] [Finite X]
    [MulAction G X] [IsPretransitive G X] (x : X) : Nat.card X ∣ Nat.card G := by
  have h := (stabilizer G x).index_dvd_card
  rwa [index_stabilizer,orbit_eq_univ,Set.ncard_univ] at h

theorem descending_dvd (G X : Type) [Group G] [Finite G] [Finite X]
    [MulAction G X] (k : ℕ) (hk : k ≤ Nat.card X)
    [IsMultiplyPretransitive G X k] :
    (Nat.card X).descFactorial k ∣ Nat.card G := by
  classical
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hk
  let f := (Fin.castLEEmb hk).trans (Fintype.equivFin X).symm.toEmbedding
  have h := transitive_card_dvd G (Fin k ↪ X) f
  rwa [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,
    ←Nat.card_eq_fintype_card] at h

theorem prime_cycle_divisibility {X : Type} [Fintype X]
    (K : Subgroup (Perm X)) [IsPreprimitive K X]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card K)
    (hlo : p < Nat.card X) (hhi : Nat.card X < 2*p) :
    (Nat.card X).descFactorial (Nat.card X - p + 1) ∣ Nat.card K := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=K) p hd
  let g : Perm X := x
  have hg : orderOf g = p := by simpa [g,Subgroup.orderOf_mk] using hx
  have hcycle : g.IsCycle := Perm.isCycle_of_prime_order (by rw [hg]; exact hp) (by
    rw [hg]
    exact g.support.card_le_univ.trans_lt (by simpa [Nat.card_eq_fintype_card] using hhi))
  have hsize : g.support.card = p := hcycle.orderOf.symm.trans hg
  let n := Nat.card X - p - 1
  have hn : Nat.card X - p + 1 = n+2 := by unfold n; omega
  have hk : n+2 < Nat.card X := by have := hp.two_le;omega
  have hi : IsMultiplyPreprimitive K X (n+2) := by
    apply IsPreprimitive.isMultiplyPreprimitive (inferInstance : IsPreprimitive K X)
      (s:=(g.support : Set X)ᶜ) _ hk
    · haveI := Perm.isPretransitive_of_isCycle_mem (G:=K) hcycle x.property
      apply IsPreprimitive.of_prime_card
      convert hp using 1
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←hsize]
      congr 1
      ext y
      simp [SubMulAction.mem_ofFixingSubgroup_iff]
    · have h := Set.ncard_add_ncard_compl (g.support:Set X)
      rw [Set.ncard_coe_finset,hsize] at h
      omega
  rw [hn]
  exact descending_dvd K X (n+2) hk.le

#print axioms prime_cycle_divisibility
theorem coatom_divisibility {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : IsCoatom H) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card G) (hlo : p < H.index) (hhi : H.index < 2*p) :
    H.index.descFactorial (H.index - p + 1) ∣ Nat.card G := by
  classical
  let X := G ⧸ H
  letI := Fintype.ofFinite (G ⧸ H)
  haveI : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp
    (Subgroup.one_lt_index_of_ne_top hH.1)
  haveI : IsPreprimitive G (G ⧸ H) := by
    rw [←isCoatom_stabilizer_iff_preprimitive G ((1:G) : G ⧸ H),stabilizer_quotient]
    exact hH
  let ρ := MulAction.toPermHom G (G ⧸ H)
  let f : (G ⧸ H) →ₑ[ρ.rangeRestrict] (G ⧸ H) := ⟨id,fun _ _ => rfl⟩
  haveI : IsPreprimitive ρ.range (G ⧸ H) :=
    IsPreprimitive.of_surjective (f:=f) Function.surjective_id
  have he : Nat.card ρ.range = Nat.card G :=
    (Nat.card_congr (ρ.ofInjective (cosetAction_injective_of_simple H hH.1)).toEquiv).symm
  rw [←he] at hd ⊢
  exact prime_cycle_divisibility ρ.range hp hd hlo hhi

#print axioms coatom_divisibility

end

end HS.AlmostSimple
