module
public import Bridge.ChevalleyOuter
import CFSG.LieType.Ree.SuzukiReeOuterTwoPart
import CFSG.SignalizerFunctorTheorem.CatalogBridge.SmallReeWard

public section
namespace HS.Classified
open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley HS.AlmostSimple HS.AlmostSimple.Weighted
open CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Ree
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {S : Type} [Group S] {p f : ℕ}

theorem g2_outer (h : ChevalleyExceptionalModel S .G2 p f) :
    Nat.card (Outer S) ∣ outer .g2 (p^f) f := by
  obtain ⟨hp,hf,hg⟩ := h.1
  have hq : 3 ≤ p^f := hg.2
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .G2 h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  have hfdiv : f ∣ outer .g2 (p^f) f := by
    by_cases h4 : p^f = 4
    · have hd := (dvd_pow_self p (Nat.ne_of_gt hf)).trans h4.dvd
      have hp2 : p = 2 := by
        have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst p
      have he : f = 2 := (Nat.pow_right_injective (by decide : (1:ℕ) < 2)) (h4.trans (by decide))
      subst f
      decide
    · simp [outer,h4,automorphismFactor]
  rcases eq_or_ne p 3 with rfl|hp3
  · letI : CharP K ReeTag.G2.prime := finite_field_prime_power_characteristic hp hf hK
    obtain ⟨_,_,⟨φ,_,hs,hker⟩,_⟩ := G2_three_exact_automorphism_normal_form hf K hK
    have he := card_outer_eq_of_ker_eq_inner φ hs hker
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at he
    refine he.dvd.trans ?_
    have ht : 3^f ≠ 4 := by
      intro he
      exact (by decide : ¬ 3 ∣ 4) (he ▸ dvd_pow_self 3 (Nat.ne_of_gt hf))
    simp [outer,ht,automorphismFactor]
  rcases eq_or_ne p 2 with rfl|hp2
  · have h2 : 2 ≤ f := by
      by_contra! hl
      have he : f=1 := by omega
      norm_num [he] at hq
    obtain ⟨_,φ,_,hs,hker,_⟩ :=
      CFSG.ComponentClassification.UnbalancedCatalog.even_G2_exact_automorphism_normal_form h2 K hK
    rwa [card_outer_eq_of_ker_eq_inner φ hs hker,(card_ringAut_and_isCyclic hp K hK).1]
  · obtain ⟨_,φ,_,hs,hker,_⟩ := odd_F4_and_nonexceptional_G2_automorphism_normal_form
      hp hp2 hf K hK .G2 (.inr ⟨rfl,hp3⟩)
    rwa [card_outer_eq_of_ker_eq_inner φ hs hker,(card_ringAut_and_isCyclic hp K hK).1]

theorem f4_outer (h : ChevalleyExceptionalModel S .F4 p f) :
    Nat.card (Outer S) ∣ 2 * f := by
  obtain ⟨hp,hf,_⟩ := h.1
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .F4 h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  rcases eq_or_ne p 2 with rfl|hp2
  · letI : CharP K ReeTag.F4.prime := finite_field_prime_power_characteristic hp hf hK
    obtain ⟨_,_,⟨φ,_,hs,hker⟩,_⟩ := even_F4_exact_automorphism_normal_form hf K hK
    have he := card_outer_eq_of_ker_eq_inner φ hs hker
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at he
    exact he.dvd
  · obtain ⟨_,φ,_,hs,hker,_⟩ := odd_F4_and_nonexceptional_G2_automorphism_normal_form
      hp hp2 hf K hK .F4 (.inl rfl)
    rw [card_outer_eq_of_ker_eq_inner φ hs hker,(card_ringAut_and_isCyclic hp K hK).1]
    exact dvd_mul_left _ _

#print axioms g2_outer
#print axioms f4_outer

theorem triality_outer (h : ChevalleyExceptionalModel S .trialityD4 p f) :
    Nat.card (Outer S) ∣ 3 * f := by
  obtain ⟨hp,hf,_⟩ := h.1
  obtain ⟨K,_,_,σ,hK,hσ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card .D4 hp hf h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  rcases eq_or_ne p 2 with rfl|h2
  · obtain ⟨_,_,⟨α,_,ha,hker,_⟩,_,hc,_⟩ := even_triality_exact_automorphism_normal_form hf K hK σ hσ
    exact ((card_outer_eq_of_ker_eq_inner α ha hker).trans hc).dvd
  · obtain ⟨_,_,⟨α,_,ha,hker,_⟩,_,hc,_⟩ := odd_triality_exact_automorphism_normal_form hp h2 hf K hK σ hσ
    exact ((card_outer_eq_of_ker_eq_inner α ha hker).trans hc).dvd

theorem ree_outer (h : ReeTitsModel S .twistedG2 p f) :
    Nat.card (Outer S) ∣ f := by
  obtain ⟨_,_,rfl,⟨a,ha,hfa⟩,he⟩ := small_Ree_model_Schreier S p f h
  obtain ⟨_,b,hb,K,_,_,hK,heq⟩ := h
  obtain rfl : b=a := by omega
  letI : CharP K ReeTag.G2.prime := finite_field_prime_power_characteristic Nat.prime_three (by omega) hK
  obtain ⟨u⟩ := he b K hfa hK heq
  have hK' : Nat.card K = 3 ^ (2*b+1) := hK.trans (congrArg (3^·) hb)
  rw [Nat.card_congr (equivalence u).toEquiv]
  let C := ReeTag.G2.reeGamma K b
  let π := QuotientGroup.mk' (inner C)
  let ψ := π.comp (ReeTag.G2.reeGammaFieldAutHom K b)
  have hs : Function.Surjective ψ := by
    intro y
    obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective (inner C) y
    obtain ⟨x,τ,hτ⟩ :=
      CFSG.SignalizerFunctorTheorem.CatalogBridge.smallReeOuterIsField b ha K hK' α
    refine ⟨τ,?_⟩
    have hi : π (MulAut.conj x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
    rw [hτ,map_mul,hi,one_mul]
    rfl
  have hd := Subgroup.card_dvd_of_surjective hs
  rw [(card_ringAut_and_isCyclic Nat.prime_three K hK).1] at hd
  exact hd

#print axioms triality_outer
#print axioms ree_outer



theorem outer_bound {e : ExceptionalFamily} (h : Actual S e p f) :
    Nat.card (OuterAut S) ∣ outer e (p^f) f := by
  change Nat.card (Outer S) ∣ _
  cases e with
  | suzuki =>
    simpa [outer,automorphismFactor] using
      (CFSG.LieType.Suzuki.Suzuki_model_and_perfect_cover_outer_cyclicity.{0} S p f h).1.2.1
  | ree => simpa [outer,automorphismFactor] using ree_outer h
  | f4Twisted =>
    have hc := (CFSG.ComponentClassification.UnbalancedCatalog.large_Ree_model_field_outer_group_and_inner_involutions S p f h).2.2.2.2.1
    simpa [outer,automorphismFactor] using hc.dvd
  | g2 => exact g2_outer h
  | f4 => exact f4_outer h
  | d4Twisted => exact triality_outer h
  | e6 => exact e6_outer h
  | e6Twisted => exact e6_twisted_outer h
  | e7 => exact e7_outer h
  | e8 => exact e8_outer h

#print axioms outer_bound


end HS.Classified
