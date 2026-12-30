module
public import Bridge.ExceptionalOrders
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.LieType.Chevalley.OrdinaryExceptionalOuterTwoPart
import CFSG.LieType.Chevalley.E6OuterOrder
import CFSG.LieType.Chevalley.TwistedE6OuterOrder

public section
namespace HS.Classified
open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley HS.AlmostSimple HS.AlmostSimple.Weighted
open CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)
open CFSG.LieType.Ree (ReeTag)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {S : Type} [Group S] {p f : ℕ}

theorem e6_outer (h : ChevalleyExceptionalModel S .E6 p f) :
    Nat.card (Outer S) ∣ outer .e6 (p^f) f := by
  have hp := h.1.1
  have hf := h.1.2.1
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .E6 h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  refine (card_outer_adjointGroup_E6_dvd hp hf K hK).trans ?_
  by_cases ht : p^f = 2
  · have ht' : f=1 := by
      rcases (show f=1 ∨ 2 ≤ f by omega) with h|h
      · exact h
      have hu := (Nat.pow_le_pow_right hp.pos h).trans_eq ht
      nlinarith [hp.two_le]
    rw [ht,ht']
    decide
  · simp only [outer,ht,automorphismFactor,reduceCtorEq,false_and,false_or,ite_false]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left 3 _)) dvd_rfl

#print axioms e6_outer

theorem e7_outer (h : ChevalleyExceptionalModel S .E7 p f) :
    Nat.card (Outer S) ∣ 2 * f := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .E7 h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  exact (ordinary_E_outer_order_Cartan_divisor .E7 (Or.inr (Or.inl rfl)) h.1.1 h.1.2.1 K hK
    2 1 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))).1

theorem e8_outer (h : ChevalleyExceptionalModel S .E8 p f) :
    Nat.card (Outer S) ∣ 1 * f := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .E8 h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  exact (ordinary_E_outer_order_Cartan_divisor .E8 (Or.inr (Or.inr rfl)) h.1.1 h.1.2.1 K hK
    1 1 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))).1

theorem e6_twisted_outer (h : ChevalleyExceptionalModel S .twistedE6 p f) :
    Nat.card (Outer S) ∣ 6 * f := by
  obtain ⟨K,_,_,σ,hK,hσ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card .E6 h.1.1 h.1.2.1 h.2
  rw [Nat.card_congr (equivalence e).toEquiv]
  refine (card_outer_twistedE6RootGroup_dvd h.1.1 h.1.2.1 K hK σ hσ).trans ?_
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left 3 _)) dvd_rfl

#print axioms e7_outer
#print axioms e8_outer
#print axioms e6_twisted_outer


end HS.Classified
