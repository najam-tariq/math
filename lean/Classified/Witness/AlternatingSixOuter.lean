module

public import Witness.AlternatingSixGenerators
public import Witness.SocleOuter

@[expose] public section

open Equiv
namespace HS.AlmostSimple

def a6FiveImages : Finset (Perm (Fin 6)) :=
  (smallPerms 6).filter (fun p => p^5=1 ∧ p≠1)

def a6TwoImages : Finset (Perm (Fin 6)) :=
  (smallPerms 6).filter (fun p => Perm.sign p=1 ∧ p^2=1 ∧
    (cycleFiveSix^2*p)^4=1 ∧ (cycleFiveSix^2*p)^2≠1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem a6FiveImages_card : a6FiveImages.card = 144 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem a6TwoImages_card : a6TwoImages.card = 10 := by decide +kernel

noncomputable def a6FiveImage (e : MulAut A6) : a6FiveImages := by
  refine ⟨e genFive,Finset.mem_filter.mpr ⟨by rw [smallPerms_eq]; simp, ?_⟩⟩
  have h : orderOf (e genFive : Perm (Fin 6)) = 5 := calc
    _ = orderOf (e genFive) := orderOf_injective A6.subtype Subtype.coe_injective (e genFive)
    _ = orderOf genFive := orderOf_injective e.toMonoidHom e.injective _
    _ = _ := (orderOf_injective A6.subtype Subtype.coe_injective genFive).symm.trans cycleFiveSix_order
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime_iff.mp h

theorem a6FiveConjugator_exists (p : a6FiveImages) :
    ∃ e : Perm (Fin 6), e * (p : Perm (Fin 6)) * e⁻¹ = cycleFiveSix := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (Finset.mem_filter.mp p.property).2
  have ho : orderOf (p : Perm (Fin 6)) = 5 := orderOf_eq_prime h.1 h.2
  exact isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_of_order_five ho).trans (cycleType_of_order_five cycleFiveSix_order).symm))

noncomputable def a6FiveConjugator (p : a6FiveImages) : Perm (Fin 6) :=
  Classical.choose (a6FiveConjugator_exists p)

theorem a6FiveConjugator_spec (p : a6FiveImages) :
    a6FiveConjugator p * (p : Perm (Fin 6)) * (a6FiveConjugator p)⁻¹ = cycleFiveSix :=
  Classical.choose_spec (a6FiveConjugator_exists p)

theorem a6_two_power : genTwo^2 = 1 := by
  apply Subtype.ext
  decide +kernel

theorem a6_pair_fourth : (genFive^2*genTwo)^4 = 1 := by
  apply Subtype.ext
  decide +kernel

theorem a6_pair_square_ne : (genFive^2*genTwo)^2 ≠ 1 := by
  intro h
  have h' : ((genFive^2*genTwo)^2 : A6).val ≠ 1 := by decide +kernel
  exact h' (congrArg Subtype.val h)

noncomputable def a6TwoImage (e : MulAut A6) : a6TwoImages := by
  let a := a6FiveConjugator (a6FiveImage e)
  let F : A6 →* Perm (Fin 6) :=
    (MulAut.conj a).toMonoidHom.comp ((alternatingGroup (Fin 6)).subtype.comp e.toMonoidHom)
  have hF : F genFive = cycleFiveSix := a6FiveConjugator_spec (a6FiveImage e)
  have hEven : Perm.sign (F genTwo) = 1 := by
    simp [F,MulAut.conj_apply,Perm.mem_alternatingGroup.mp (e genTwo).property]
  refine ⟨F genTwo,Finset.mem_filter.mpr ⟨by rw [smallPerms_eq]; simp, ?_⟩⟩
  refine ⟨hEven,?_,?_,?_⟩
  · simpa only [map_pow,map_one] using congrArg F a6_two_power
  · simpa only [map_pow,map_mul,hF,map_one] using congrArg F a6_pair_fourth
  · intro h
    have hi : Function.Injective F := (MulAut.conj a).injective.comp
      (Subtype.coe_injective.comp e.injective)
    apply a6_pair_square_ne
    apply hi
    simpa only [map_pow,map_mul,hF,map_one] using h

theorem a6Automorphism_card_le :
    Nat.card (MulAut A6) ≤ 1440 := by
  let F : MulAut A6 → a6FiveImages × a6TwoImages := fun e => (a6FiveImage e,a6TwoImage e)
  have hF : Function.Injective F := by
    intro e d he
    have h1 : a6FiveImage e = a6FiveImage d := congrArg Prod.fst he
    have ha : e genFive = d genFive := Subtype.ext
      (congrArg (fun u : a6FiveImages => (u : Perm (Fin 6))) h1)
    have h2 := congrArg (fun q : a6FiveImages × a6TwoImages => (q.2 : Perm (Fin 6))) he
    change a6FiveConjugator (a6FiveImage e) * (e genTwo : Perm (Fin 6)) *
      (a6FiveConjugator (a6FiveImage e))⁻¹ =
      a6FiveConjugator (a6FiveImage d) * (d genTwo : Perm (Fin 6)) *
      (a6FiveConjugator (a6FiveImage d))⁻¹ at h2
    rw [h1] at h2
    have hb : e genTwo = d genTwo := Subtype.ext (mul_left_cancel (mul_right_cancel h2))
    have hEq : e.toMonoidHom = d.toMonoidHom := MonoidHom.eq_of_eqOn_dense a6Generators_generate
      (by
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl|rfl
        · exact ha
        · exact hb)
    exact MulEquiv.ext (fun x => DFunLike.congr_fun hEq x)
  have h := Nat.card_le_card_of_injective F hF
  have h1 : Nat.card a6FiveImages = 144 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,a6FiveImages_card]
  have h2 : Nat.card a6TwoImages = 10 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,a6TwoImages_card]
  rw [Nat.card_prod,h1,h2] at h
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem a6TwoGenerators_centralizer :
    (smallPerms 6).filter (fun p => p * (genFive : Perm (Fin 6)) = (genFive : Perm (Fin 6))*p ∧
      p * (genTwo : Perm (Fin 6)) = (genTwo : Perm (Fin 6))*p) = {1} := by decide +kernel

theorem a6_centralizer_in_six (g : Perm (Fin 6))
    (h : ∀ n : A6, Commute g (n : Perm (Fin 6))) : g=1 := by
  have hm : g ∈ (smallPerms 6).filter (fun p => p * (genFive : Perm (Fin 6)) = (genFive : Perm (Fin 6))*p ∧
      p * (genTwo : Perm (Fin 6)) = (genTwo : Perm (Fin 6))*p) := by
    exact Finset.mem_filter.mpr ⟨smallPerms_eq 6 ▸ Finset.mem_univ _,h genFive,h genTwo⟩
  exact Finset.mem_singleton.mp (a6TwoGenerators_centralizer ▸ hm)

theorem a6InnerAut_card : Nat.card (innerAut A6) = 360 := by
  have hInj : Function.Injective (MulAut.conj : A6 →* MulAut A6) := by
    intro g h he
    have h' : (MulAut.conjNormal : Perm (Fin 6) →* MulAut A6) g =
        (MulAut.conjNormal : Perm (Fin 6) →* MulAut A6) h := by
      rwa [conjNormal_on_socle A6 g,conjNormal_on_socle A6 h]
    exact Subtype.ext (conjNormal_injective A6 a6_centralizer_in_six h')
  exact (Nat.card_congr (Equiv.ofInjective (MulAut.conj : A6 →* MulAut A6) hInj)).symm.trans
    alternatingSix_card_actual

theorem a6OuterAut_dvd_four : Nat.card (OuterAut A6) ∣ 4 := by
  have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut A6)
  rw [a6InnerAut_card] at hm
  change Nat.card (MulAut A6) = Nat.card (OuterAut A6)*360 at hm
  have hle := a6Automorphism_card_le
  rw [hm] at hle
  let a := swap (0 : Fin 6) 1
  let g := toOuterAut A6 a
  have hpow : g^2 = 1 := by
    have ha : a^2=1 := by decide +kernel
    simpa only [map_pow,map_one] using congrArg (toOuterAut A6) ha
  have hne : g≠1 := by
    intro h
    have hm : a ∈ (toOuterAut A6).ker := h
    rw [toOuterAut_ker A6 a6_centralizer_in_six] at hm
    have hs := Perm.mem_alternatingGroup.mp hm
    have hOdd : Perm.sign a ≠ 1 := by decide +kernel
    exact hOdd hs
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have horder : orderOf g = 2 := orderOf_eq_prime hpow hne
  have hdvd := orderOf_dvd_natCard g
  rw [horder] at hdvd
  have hp : 0 < Nat.card (OuterAut A6) := by
    letI : Finite (OuterAut A6) := inferInstanceAs (Finite (MulAut A6 ⧸ innerAut A6))
    exact Nat.card_pos
  have hh : Nat.card (OuterAut A6)=2 ∨ Nat.card (OuterAut A6)=4 := by omega
  rcases hh with h|h
  · exact h.symm ▸ (by decide : 2 ∣ 4)
  · exact h.symm ▸ (by decide : 4 ∣ 4)

/-- A group isomorphism transports outer automorphisms, respecting the
actual normal subgroup of inner conjugations. -/
def outerAutCongr {S T : Type*} [Group S] [Group T] (e : S ≃* T) :
    OuterAut S ≃* OuterAut T := by
  let c : MulAut S ≃* MulAut T :=
    { toFun := fun f => e.symm.trans (f.trans e)
      invFun := fun f => e.trans (f.trans e.symm)
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp
      map_mul' := fun f g => by ext x; simp [MulAut.mul_apply] }
  have hc : (innerAut S).map c.toMonoidHom = innerAut T := by
    ext f
    constructor
    · rintro ⟨g,⟨x,rfl⟩,rfl⟩
      refine ⟨e x,?_⟩
      ext y
      simp [c,MulAut.conj_apply]
    · rintro ⟨y,rfl⟩
      refine ⟨MulAut.conj (e.symm y),⟨e.symm y,rfl⟩,?_⟩
      ext x
      simp [c,MulAut.conj_apply]
  exact QuotientGroup.congr (innerAut S) (innerAut T) c hc

/-- The complete A₆ branch for a finite almost-simple extension whose socle
is identified with the actual alternating group. -/
theorem alternatingSix_extension_of_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* A6)
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G := by
  have hOuter := Nat.card_congr (outerAutCongr e).toEquiv
  exact alternatingSix_extension_of_identification N e
    ((quotient_card_dvd_outer N hC).trans (hOuter.symm ▸ a6OuterAut_dvd_four))

#print axioms a6Automorphism_card_le
#print axioms a6OuterAut_dvd_four
#print axioms outerAutCongr
#print axioms alternatingSix_extension_of_socle

end HS.AlmostSimple
