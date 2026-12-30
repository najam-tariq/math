module

public import Witness.AlternatingFiveCore
public import Witness.AlternatingSixOuter

@[expose] public section

open Equiv
namespace HS.AlmostSimple

def a5FiveImages : Finset (Perm (Fin 5)) :=
  (smallPerms 5).filter (fun p => p^5=1 ∧ p≠1)

def a5TwoImages : Finset (Perm (Fin 5)) :=
  (smallPerms 5).filter (fun p => Perm.sign p=1 ∧ p^2=1 ∧ (cycleFiveFive*p)^3=1)

set_option maxRecDepth 12000 in
theorem a5FiveImages_card : a5FiveImages.card = 24 := by decide +kernel

set_option maxRecDepth 12000 in
theorem a5TwoImages_card : a5TwoImages.card = 5 := by decide +kernel

theorem cycleType_order_five_on_five {g : Perm (Fin 5)} (hg : orderOf g = 5) :
    g.cycleType = {5} := by
  have hp : (orderOf g).Prime := by rw [hg]; decide
  obtain ⟨k,hk⟩ := Perm.cycleType_prime_order hp
  rw [hg] at hk
  have hs := g.support.card_le_univ
  rw [← Perm.sum_cycleType, hk, Multiset.sum_replicate] at hs
  simp only [smul_eq_mul,Fintype.card_fin] at hs
  have : k=0 := by omega
  simpa [this] using hk

def a5FiveImage (e : MulAut A5) : a5FiveImages := by
  refine ⟨e fiveGenA,Finset.mem_filter.mpr ⟨by rw [smallPerms_eq]; simp, ?_⟩⟩
  have h : orderOf (e fiveGenA : Perm (Fin 5)) = 5 := calc
    _ = orderOf (e fiveGenA) := orderOf_injective A5.subtype Subtype.coe_injective (e fiveGenA)
    _ = orderOf fiveGenA := orderOf_injective e.toMonoidHom e.injective _
    _ = _ := five_genA_order
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime_iff.mp h

theorem cycleFiveFive_order : orderOf cycleFiveFive = 5 :=
  (orderOf_injective A5.subtype Subtype.coe_injective fiveGenA).trans five_genA_order

theorem a5FiveConjugator_exists (p : a5FiveImages) :
    ∃ e : Perm (Fin 5), e * (p : Perm (Fin 5)) * e⁻¹ = cycleFiveFive := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (Finset.mem_filter.mp p.property).2
  have ho : orderOf (p : Perm (Fin 5)) = 5 := orderOf_eq_prime h.1 h.2
  exact isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_five_on_five ho).trans (cycleType_order_five_on_five cycleFiveFive_order).symm))

noncomputable def a5FiveConjugator (p : a5FiveImages) : Perm (Fin 5) :=
  Classical.choose (a5FiveConjugator_exists p)

theorem a5FiveConjugator_spec (p : a5FiveImages) :
    a5FiveConjugator p * (p : Perm (Fin 5)) * (a5FiveConjugator p)⁻¹ = cycleFiveFive :=
  Classical.choose_spec (a5FiveConjugator_exists p)

noncomputable def a5TwoImage (e : MulAut A5) : a5TwoImages := by
  let a := a5FiveConjugator (a5FiveImage e)
  let F : A5 →* Perm (Fin 5) :=
    (MulAut.conj a).toMonoidHom.comp (A5.subtype.comp e.toMonoidHom)
  have hF : F fiveGenA = cycleFiveFive := a5FiveConjugator_spec (a5FiveImage e)
  have hEven : Perm.sign (F fiveGenB) = 1 := by
    simp [F,MulAut.conj_apply,Perm.mem_alternatingGroup.mp (e fiveGenB).property]
  refine ⟨F fiveGenB,Finset.mem_filter.mpr ⟨by rw [smallPerms_eq]; simp, hEven,?_,?_⟩⟩
  · simpa only [map_pow,map_one] using congrArg F five_genB_power
  · simpa only [map_pow,map_mul,hF,map_one] using congrArg F five_pair_power

theorem a5Automorphism_card_le : Nat.card (MulAut A5) ≤ 120 := by
  let F : MulAut A5 → a5FiveImages × a5TwoImages := fun e => (a5FiveImage e,a5TwoImage e)
  have hF : Function.Injective F := by
    intro e d he
    have h1 : a5FiveImage e = a5FiveImage d := congrArg Prod.fst he
    have ha : e fiveGenA = d fiveGenA :=
      Subtype.ext (congrArg (fun u : a5FiveImages => (u : Perm (Fin 5))) h1)
    have h2 := congrArg (fun q : a5FiveImages × a5TwoImages => (q.2 : Perm (Fin 5))) he
    change a5FiveConjugator (a5FiveImage e) * (e fiveGenB : Perm (Fin 5)) *
      (a5FiveConjugator (a5FiveImage e))⁻¹ =
      a5FiveConjugator (a5FiveImage d) * (d fiveGenB : Perm (Fin 5)) *
      (a5FiveConjugator (a5FiveImage d))⁻¹ at h2
    rw [h1] at h2
    have hb : e fiveGenB = d fiveGenB := Subtype.ext (mul_left_cancel (mul_right_cancel h2))
    have hEq : e.toMonoidHom = d.toMonoidHom := MonoidHom.eq_of_eqOn_dense a5_generators_generate
      (by
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl|rfl
        · exact ha
        · exact hb)
    exact MulEquiv.ext (fun x => DFunLike.congr_fun hEq x)
  have h := Nat.card_le_card_of_injective F hF
  have h1 : Nat.card a5FiveImages = 24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,a5FiveImages_card]
  have h2 : Nat.card a5TwoImages = 5 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,a5TwoImages_card]
  rw [Nat.card_prod,h1,h2] at h
  exact h

set_option maxRecDepth 12000 in
theorem a5TwoGenerators_centralizer :
    (smallPerms 5).filter (fun p => p*(fiveGenA : Perm (Fin 5)) = (fiveGenA : Perm (Fin 5))*p ∧
      p*(fiveGenB : Perm (Fin 5)) = (fiveGenB : Perm (Fin 5))*p) = {1} := by decide +kernel

theorem a5_centralizer_in_five (g : Perm (Fin 5))
    (h : ∀ n : A5, Commute g (n : Perm (Fin 5))) : g=1 := by
  have hm : g ∈ (smallPerms 5).filter
      (fun p => p*(fiveGenA : Perm (Fin 5)) = (fiveGenA : Perm (Fin 5))*p ∧
        p*(fiveGenB : Perm (Fin 5)) = (fiveGenB : Perm (Fin 5))*p) :=
    Finset.mem_filter.mpr ⟨smallPerms_eq 5 ▸ Finset.mem_univ _,h fiveGenA,h fiveGenB⟩
  exact Finset.mem_singleton.mp (a5TwoGenerators_centralizer ▸ hm)

theorem permFive_card : Nat.card (Perm (Fin 5)) = 120 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

/-- Conjugation gives the actual isomorphism from S₅ to Aut(A₅). -/
noncomputable def permFive_equiv_a5Aut : Perm (Fin 5) ≃* MulAut A5 := by
  let f : Perm (Fin 5) →* MulAut A5 := MulAut.conjNormal
  have hi : Function.Injective f := conjNormal_injective A5 a5_centralizer_in_five
  exact MulEquiv.ofBijective f (hi.bijective_of_nat_card_le
    (a5Automorphism_card_le.trans_eq permFive_card.symm))

theorem a5InnerAut_card : Nat.card (innerAut A5) = 60 := by
  have hI : Function.Injective (MulAut.conj : A5 →* MulAut A5) := by
    intro x y h
    have h' : (MulAut.conjNormal : Perm (Fin 5) →* MulAut A5) x =
        (MulAut.conjNormal : Perm (Fin 5) →* MulAut A5) y := by
      rwa [conjNormal_on_socle A5 x,conjNormal_on_socle A5 y]
    exact Subtype.ext (conjNormal_injective A5 a5_centralizer_in_five h')
  exact ((Nat.card_congr (Equiv.ofInjective (MulAut.conj : A5 →* MulAut A5) hI)).symm).trans
    alternatingFive_card

theorem a5OuterAut_card : Nat.card (OuterAut A5) = 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut A5)
  rw [← Nat.card_congr permFive_equiv_a5Aut.toEquiv, permFive_card, a5InnerAut_card] at h
  change 120 = Nat.card (OuterAut A5)*60 at h
  omega

#print axioms a5Automorphism_card_le
#print axioms permFive_equiv_a5Aut
#print axioms a5OuterAut_card

end HS.AlmostSimple
