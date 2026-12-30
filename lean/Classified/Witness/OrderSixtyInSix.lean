module

public import Witness.AlternatingFiveOuter
public import Witness.AlternatingSixGroups

@[expose] public section

open Equiv
open scoped Pointwise
namespace HS.AlmostSimple

/-- A sign character on an order-60 subgroup of S₆ cannot be onto:
the kernel would be one of the excluded order-30 subgroups of A₆. -/
theorem permSix_sign_of_card_sixty {G : Type} [Group G] [Finite G] (hG : Nat.card G=60)
    (f : G →* Perm (Fin 6)) (hf : Function.Injective f) (x : G) :
    Perm.sign (f x) = 1 := by
  by_contra hx
  let s : G →* ℤˣ := Perm.sign.comp f
  have hx' : s x = -1 := (Int.units_eq_one_or (s x)).resolve_left hx
  have hs : Function.Surjective s := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1,map_one s⟩
    · exact ⟨x,hx'⟩
  have hQ := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective s hs).toEquiv
  have hUnits : Nat.card (ℤˣ) = 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units_int]
  rw [hUnits] at hQ
  have hSize := Subgroup.card_eq_card_quotient_mul_card_subgroup s.ker
  rw [hG,hQ] at hSize
  have h30 : Nat.card s.ker=30 := by omega
  exact a6_forbidden_orders (f.comp s.ker.subtype) (hf.comp Subtype.coe_injective)
    (fun y => y.property) (Or.inr (Or.inr (Or.inl h30)))

/-- An order-60 subgroup of A₆ is isomorphic to A₅. Use the faithful
six-coset action of A₆: its image is the alternating group, and the
subgroup fixes one of the six cosets. -/
noncomputable def alternatingSix_card_sixty_equiv_A5 (H : Subgroup A6)
    (hH : Nat.card H = 60) : H ≃* A5 := by
  classical
  letI : IsSimpleGroup A6 := alternatingSix_isSimpleGroup
  let X := A6 ⧸ H
  letI : Fintype X := Fintype.ofFinite X
  have hi := H.index_mul_card
  rw [hH,alternatingSix_card_actual] at hi
  have hX : Nat.card X = 6 := by
    change H.index=6
    omega
  have hProper : H ≠ ⊤ := by
    intro h
    rw [h,Subgroup.card_top,alternatingSix_card_actual] at hH
    contradiction
  let f : A6 →* Perm X := MulAction.toPermHom A6 X
  have hfi : Function.Injective f := cosetAction_injective_of_simple H hProper
  have hR := Nat.card_congr (f.ofInjective hfi).toEquiv
  have hs : Nat.card (Perm X) = 720 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,← Nat.card_eq_fintype_card,hX]
    decide
  have hF := f.range.index_mul_card
  rw [← hR,alternatingSix_card_actual,hs] at hF
  have hRange : f.range = alternatingGroup X :=
    Perm.eq_alternatingGroup_of_index_eq_two (by omega)
  let F : A6 ≃* alternatingGroup X := (f.ofInjective hfi).trans (MulEquiv.subgroupCongr hRange)
  let x0 : X := QuotientGroup.mk (1 : A6)
  let s : Finset X := Finset.univ.erase x0
  have hs5 : Fintype.card s = 5 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ,
      ← Nat.card_eq_fintype_card,hX]
  let es := Fintype.equivFinOfCardEq hs5
  let inclusion := alternatingGroup.ofSubtype s
  have incI : Function.Injective inclusion := fun a b h =>
    Subtype.ext (Perm.ofSubtype_injective (congrArg Subtype.val h))
  let er := inclusion.ofInjective incI
  have hMem (y : H) : F y ∈ inclusion.range := by
    apply (alternatingGroup.mem_range_ofSubtype_iff s (F y)).mpr
    have hFix : (F (y:A6) : Perm X) x0 = x0 := by
      change MulAction.toPermHom A6 X (y:A6) x0 = x0
      change (y:A6) ∈ MulAction.stabilizer A6 x0
      rw [show x0 = ((1 : A6) : A6 ⧸ H) from rfl, MulAction.stabilizer_quotient]
      exact y.property
    intro z hz
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro hh
    subst z
    exact Perm.mem_support.mp hz hFix
  let u : H →* inclusion.range := (F.toMonoidHom.comp H.subtype).codRestrict inclusion.range hMem
  have hui : Function.Injective u := fun x y h =>
    Subtype.ext (F.injective (congrArg Subtype.val h))
  let v : H →* A5 := es.altCongrHom.toMonoidHom.comp (er.symm.toMonoidHom.comp u)
  have hvi : Function.Injective v := es.altCongrHom.injective.comp (er.symm.injective.comp hui)
  exact MulEquiv.ofBijective v (hvi.bijective_of_nat_card_le
    (alternatingFive_card.trans_le hH.ge))

/-- Any group of order 60 acting faithfully on six labelled points is A₅. -/
noncomputable def orderSixty_equiv_A5_of_permSix {G : Type} [Group G] [Finite G]
    (hG : Nat.card G=60) (f : G →* Perm (Fin 6)) (hf : Function.Injective f) : G ≃* A5 := by
  let e : G →* A6 := f.codRestrict A6 (fun g =>
    Perm.mem_alternatingGroup.mpr (permSix_sign_of_card_sixty hG f hf g))
  have hi : Function.Injective e := fun a b h => hf (congrArg Subtype.val h)
  let er := e.ofInjective hi
  exact er.trans (alternatingSix_card_sixty_equiv_A5 e.range
    ((Nat.card_congr er.toEquiv).symm.trans hG))

#print axioms permSix_sign_of_card_sixty
#print axioms alternatingSix_card_sixty_equiv_A5
#print axioms orderSixty_equiv_A5_of_permSix

end HS.AlmostSimple
