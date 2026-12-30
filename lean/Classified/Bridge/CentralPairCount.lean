module

public import Mathlib

public section

/-! Commuting pair counts in a finite class two group with center of prime order. -/
namespace HS.AlmostSimple

noncomputable section
open Subgroup Finset
open scoped commutatorElement
namespace CentralPair

variable {P : Type*} [Group P]
variable (hc : commutator P ≤ center P)

include hc in
theorem pair_mem (x y : P) : ⁅x,y⁆ ∈ center P :=
  hc (commutator_mem_commutator (mem_top x) (mem_top y))

variable {A : Type*} [Group A]

def pairing (hc : commutator P ≤ center P) (x : P) (f : A →* P) : A →* center P where
  toFun a := ⟨⁅x,f a⁆, pair_mem hc _ _⟩
  map_one' := by apply Subtype.ext; change ⁅x,f 1⁆ = 1; simp [commutatorElement_def]
  map_mul' a b := by
    apply Subtype.ext
    change ⁅x,f (a*b)⁆ = ⁅x,f a⁆ * ⁅x,f b⁆
    rw [map_mul]
    have h := mem_center_iff.mp (pair_mem hc x (f b)) (f a)
    calc
      _ = ⁅x,f a⁆ * (f a * ⁅x,f b⁆) * (f a)⁻¹ := by simp only [commutatorElement_def]; group
      _ = _ := by rw [h, ← mul_assoc, mul_inv_cancel_right]

theorem pairing_kernel (x : P) (f : A →* P) (a : A) :
    a ∈ (pairing hc x f).ker ↔ x * f a = f a * x := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  exact commutatorElement_eq_one_iff_mul_comm

open scoped Classical

include hc in
theorem row [Finite P] [Fintype A] (hp : Nat.Prime (Nat.card (center P)))
    (x : P) (f : A →* P) :
    (∑ a : A, if x * f a = f a * x then Nat.card (center P) else 0) =
      Nat.card A + if ∀ a, x * f a = f a * x then (Nat.card (center P) - 1) * Nat.card A else 0 := by
  by_cases hall : ∀ a, x * f a = f a * x
  · rw [if_pos hall]
    simp only [hall, if_true, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [Nat.sub_mul, one_mul, mul_comm (Nat.card A)]
    have hb := Nat.mul_le_mul_right (Nat.card A) hp.one_lt.le
    rw [one_mul] at hb
    omega
  rw [if_neg hall,add_zero]
  let g := pairing hc x f
  have hne : g.range ≠ ⊥ := by
    intro he
    apply hall
    intro a
    rw [← pairing_kernel hc,MonoidHom.mem_ker]
    have hh : g a ∈ g.range := ⟨a,rfl⟩
    rwa [he,mem_bot] at hh
  letI : Fact (Nat.card (center P)).Prime := ⟨hp⟩
  have ht := (g.range.eq_bot_or_eq_top_of_prime_card).resolve_left hne
  have hi : g.ker.index = Nat.card (center P) := by rw [index_ker,ht,card_top]
  have hm : ∀ a, x * f a = f a * x ↔ a ∈ g.ker := fun a => (pairing_kernel hc x f a).symm
  simp only [hm, ← sum_filter, sum_const, smul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  change Nat.card g.ker * Nat.card (center P) = Nat.card A
  rw [mul_comm,← hi,index_mul_card]

#print axioms row


include hc in
theorem total [Fintype P] [Fintype A] (hp : Nat.Prime (Nat.card (center P)))
    (f : A →* P) :
    (∑ x : P, ∑ a : A, if x * f a = f a * x then Nat.card (center P) else 0) =
      Nat.card P * Nat.card A + Nat.card (centralizer (Set.range f)) *
        ((Nat.card (center P) - 1) * Nat.card A) := by
  have hm (x : P) : (∀ a, x * f a = f a * x) ↔ x ∈ centralizer (Set.range f) := by
    rw [mem_centralizer_iff]
    constructor
    · rintro h _ ⟨a,rfl⟩; exact (h a).symm
    · intro h a; exact (h _ ⟨a,rfl⟩).symm
  simp only [row hc hp,hm,sum_add_distrib,← sum_filter,sum_const,card_univ,
    smul_eq_mul,← Fintype.card_subtype,← Nat.card_eq_fintype_card]

#print axioms total


include hc in
theorem centralizer_product [Finite P] (hp : Nat.Prime (Nat.card (center P)))
    (H : Subgroup P) (hH : H ⊓ center P = ⊥) :
    Nat.card (centralizer (H : Set P)) * Nat.card H = Nat.card P := by
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite H
  have hs := total hc hp H.subtype
  have hr : Set.range H.subtype = (H : Set P) := by ext; simp
  rw [hr, sum_comm] at hs
  have hf (a : H) : (∀ x : P, (a:P) * x = x * a) ↔ a = 1 := by
    constructor
    · intro h
      have ha : (a:P) ∈ H ⊓ center P := ⟨a.property,mem_center_iff.mpr fun x => (h x).symm⟩
      rw [hH,mem_bot] at ha
      exact Subtype.ext ha
    · rintro rfl x; simp
  have hy (a : H) :
      (∑ x : P, if x * H.subtype a = H.subtype a * x then Nat.card (center P) else 0) =
        Nat.card P + if a = 1 then (Nat.card (center P) - 1) * Nat.card P else 0 := by
    have hrow := row hc hp (a:P) (MonoidHom.id P)
    simp only [MonoidHom.id_apply,hf] at hrow
    refine Eq.trans ?_ hrow
    apply sum_congr rfl
    intro x _
    exact if_congr eq_comm rfl rfl
  simp only [hy, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hs
  rw [mul_comm (Nat.card H), Nat.add_left_cancel_iff] at hs
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
  exact (show _ = _ from by rw [hs]; ring)
#print axioms centralizer_product


include hc in
theorem avoiding_center [Finite P] (hp : Nat.Prime (Nat.card (center P)))
    (H : Subgroup P) (hH : H ⊓ center P = ⊥) :
    Nat.card P * Nat.card (center P) ≤ H.index ^ 2 := by
  let C := centralizer (H : Set P)
  have hin : H ≤ C := by
    intro x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    have hm : ⁅y,x⁆ ∈ H ⊓ center P :=
      ⟨by rw [commutatorElement_def]; exact H.mul_mem (H.mul_mem (H.mul_mem hy hx) (H.inv_mem hy)) (H.inv_mem hx),
        pair_mem hc _ _⟩
    rw [hH,mem_bot] at hm
    exact commutatorElement_eq_one_iff_mul_comm.mp hm
  have hz : center P ≤ C := fun x hx => mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp hx y
  let f : H × center P → C := fun a => ⟨a.1.val * a.2.val, C.mul_mem (hin a.1.property) (hz a.2.property)⟩
  have hfi : Function.Injective f :=
    fun _ _ h => mul_injective_of_disjoint (disjoint_iff.mpr hH) (congrArg Subtype.val h)
  have hle := Nat.card_le_card_of_injective f hfi
  rw [Nat.card_prod] at hle
  have he : Nat.card C = H.index := Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((centralizer_product hc hp H hH).trans H.index_mul_card.symm)
  rw [he] at hle
  rw [← H.index_mul_card, mul_assoc, sq]
  exact Nat.mul_le_mul_left _ hle
#print axioms avoiding_center


include hc in
/-- An embedded group of class at most two with prime-order center gives
a lower bound on every proper subgroup index in a finite simple group.
The embedding need not respect any chosen action or conjugacy classes. -/
theorem index_of_embedding [Finite P] (hp : Nat.Prime (Nat.card (center P)))
    {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (f : P →* S) (hf : Function.Injective f)
    (H : Subgroup S) (hne : H ≠ ⊤) :
    Nat.card P * Nat.card (center P) ≤ H.index ^ 2 := by
  have hcore : H.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h|h
    · exact h
    · exact (hne (top_unique (h ▸ H.normalCore_le))).elim
  letI : Nontrivial (center P) := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  obtain ⟨z,hz⟩ := exists_ne (1 : center P)
  have he : f z.val ∉ H.normalCore := by
    rw [hcore,mem_bot,← map_one f]
    exact fun h => hz (Subtype.ext (hf h))
  change ¬ ∀ b : S, b * f z.val * b⁻¹ ∈ H at he
  obtain ⟨b,hb⟩ := not_forall.mp he
  let g : P →* S := (MulAut.conj b).toMonoidHom.comp f
  let J := H.comap g
  letI : Fact (Nat.card (center P)).Prime := ⟨hp⟩
  have hj : J.subgroupOf (center P) = ⊥ := by
    apply ((J.subgroupOf (center P)).eq_bot_or_eq_top_of_prime_card).resolve_right
    intro h
    exact hb (show z ∈ J.subgroupOf (center P) from h.symm ▸ mem_top _)
  have hjc : J ⊓ center P = ⊥ := by
    apply bot_unique
    intro x hx
    have ht : (⟨x,hx.2⟩ : center P) ∈ J.subgroupOf (center P) := hx.1
    rw [hj,mem_bot] at ht
    exact mem_bot.mpr (congrArg Subtype.val ht)
  have hbnd : J.index ≤ H.index := by
    rw [show J=H.comap g from rfl,index_comap,← H.relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact H.index_ne_zero_of_finite)
  exact (avoiding_center hc hp J hjc).trans (Nat.pow_le_pow_left hbnd _)
#print axioms index_of_embedding

end CentralPair

end

end HS.AlmostSimple
