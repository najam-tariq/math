module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open Equiv
open scoped Pointwise

namespace HS.AlmostSimple

/-- Explicit recursive enumeration, avoiding the generic permutation Fintype
procedure for reduction of the two closed arithmetic certificates. -/
def smallPerms : (n : ℕ) → Finset (Perm (Fin n))
  | 0 => {1}
  | n+1 => ((Finset.univ : Finset (Fin (n+1))).product (smallPerms n)).map
      Perm.decomposeFin.symm.toEmbedding

theorem smallPerms_eq (n : ℕ) : smallPerms n = Finset.univ := by
  induction n with
  | zero =>
    ext g
    have h : g = 1 := Subsingleton.elim _ _
    simp [smallPerms,h]
  | succ n ih =>
    rw [smallPerms,ih,Finset.univ_perm_fin_succ]
    congr 1

def cycleFiveSix : Perm (Fin 6) := Fin.cycleRange (4 : Fin 6)

def normalizesFiveEven (g : Perm (Fin 6)) : Prop :=
  (∃ k : Fin 5, g * cycleFiveSix * g⁻¹ = cycleFiveSix^k.val) ∧ Perm.sign g = 1

instance (g : Perm (Fin 6)) : Decidable (normalizesFiveEven g) := by
  unfold normalizesFiveEven
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem normalizesFiveEven_count : ((smallPerms 6).filter normalizesFiveEven).card = 10 := by
  decide +kernel

def orderFifteenTest (g : Perm (Fin 6)) : Prop :=
  g^15 = 1 ∧ g^3 ≠ 1 ∧ g^5 ≠ 1

instance (g : Perm (Fin 6)) : Decidable (orderFifteenTest g) := by
  unfold orderFifteenTest
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem orderFifteenTest_empty : (smallPerms 6).filter orderFifteenTest = ∅ := by
  decide +kernel

theorem no_order_fifteen (g : Perm (Fin 6)) : orderOf g ≠ 15 := by
  intro h
  have h3 : g^3 ≠ 1 := by
    intro hg
    have hd := orderOf_dvd_of_pow_eq_one hg
    rw [h] at hd
    norm_num at hd
  have h5 : g^5 ≠ 1 := by
    intro hg
    have hd := orderOf_dvd_of_pow_eq_one hg
    rw [h] at hd
    norm_num at hd
  have hmem : g ∈ (smallPerms 6).filter orderFifteenTest := by
    apply Finset.mem_filter.mpr
    exact ⟨smallPerms_eq 6 ▸ Finset.mem_univ _, h ▸ pow_orderOf_eq_one g, h3,h5⟩
  rw [orderFifteenTest_empty] at hmem
  exact Finset.notMem_empty _ hmem

theorem cycleType_of_order_five {g : Perm (Fin 6)} (hg : orderOf g = 5) :
    g.cycleType = {5} := by
  have hp : (orderOf g).Prime := by rw [hg]; decide
  obtain ⟨k,hk⟩ := Perm.cycleType_prime_order hp
  rw [hg] at hk
  have hs := g.support.card_le_univ
  rw [← Perm.sum_cycleType, hk, Multiset.sum_replicate] at hs
  simp only [smul_eq_mul, Fintype.card_fin] at hs
  have : k = 0 := by omega
  simpa [this] using hk

theorem cycleFiveSix_order : orderOf cycleFiveSix = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- A group of even permutations normalizing a subgroup of order five has
at most ten elements. Conjugating to the explicit five-cycle is allowed
in the full symmetric group because conjugation preserves evenness. -/
theorem card_le_ten_of_normal_five {G : Type} [Group G] [Finite G]
    (f : G →* Perm (Fin 6)) (hf : Function.Injective f)
    (heven : ∀ y : G, Perm.sign (f y) = 1)
    (P : Subgroup G) [P.Normal] (hP : Nat.card P = 5) : Nat.card G ≤ 10 := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (hP ▸ dvd_rfl)
  have hxf : orderOf (f (x:G)) = 5 := by
    rw [orderOf_injective f hf]
    exact (orderOf_injective P.subtype Subtype.coe_injective x).trans hx
  have ht : IsConj (f (x:G)) cycleFiveSix :=
    Perm.isConj_iff_cycleType_eq.mpr ((cycleType_of_order_five hxf).trans
      (cycleType_of_order_five cycleFiveSix_order).symm)
  obtain ⟨a,ha⟩ := isConj_iff.mp ht
  let F : G →* Perm (Fin 6) := (MulAut.conj a).toMonoidHom.comp f
  have ha' : F (x:G) = cycleFiveSix := ha
  have hx' : x ≠ 1 := by
    intro he
    rw [he,orderOf_one] at hx
    contradiction
  have hmap (y : G) : normalizesFiveEven (F y) := by
    refine ⟨?_,?_⟩
    · have hyx := Subgroup.Normal.conj_mem (H := P) (x:G) x.property y
      let z : P := ⟨y * (x:G) * y⁻¹,hyx⟩
      have hz : z ∈ Subgroup.zpowers x := mem_zpowers_of_prime_card hP hx'
      obtain ⟨k,hk,hzk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hz)
      have hn : k < 5 := by simpa [hx] using hk
      refine ⟨⟨k,hn⟩,?_⟩
      have he := congrArg (fun p : P => F (p:G)) hzk
      simpa only [Subgroup.coe_pow, map_pow, ha', z, Subgroup.coe_mk, map_mul, map_inv] using he.symm
    · simp [F,MulAut.conj_apply,heven]
  let T := (smallPerms 6).filter normalizesFiveEven
  let e (y : G) : T := ⟨F y, Finset.mem_filter.mpr ⟨by rw [smallPerms_eq]; simp,hmap y⟩⟩
  have hi : Function.Injective e := fun y z hyz =>
    hf ((MulAut.conj a).injective (congrArg Subtype.val hyz))
  have hT : Nat.card T = 10 := by
    change Nat.card ↥((smallPerms 6).filter normalizesFiveEven) = 10
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,normalizesFiveEven_count]
  exact (Nat.card_le_card_of_injective e hi).trans_eq hT

#print axioms normalizesFiveEven_count
#print axioms no_order_fifteen
#print axioms card_le_ten_of_normal_five

end HS.AlmostSimple
