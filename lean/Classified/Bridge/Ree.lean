module

public import Bridge.ReeCoordinates
public import CFSG.LieType.Chevalley.OrdinaryExceptionalOuterTwoPart
public section
namespace HS.Classified.Ree
open HS.AlmostSimple HS.AlmostSimple.Weighted CFSG.Blueprint CFSG.LieType.Ree
open CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {f : ℕ}

theorem index (h : ReeTitsModel S .twistedG2 3 f) (H : Subgroup S) (hh : H ≠ ⊤) :
    (3^f)^2 ≤ H.index := by
  obtain ⟨_,_,_,_,he⟩ := small_Ree_model_Schreier S 3 f h
  obtain ⟨ha,a,hf,K,_,_,hK,hw⟩ := h
  letI : CharP K ReeTag.G2.prime :=
    finite_field_prime_power_characteristic Nat.prime_three ha.2.1 hK
  obtain ⟨u⟩ := he a K hf hK hw
  have hK' : Nat.card K = 3^(2*a+1) := hK.trans (congrArg (3^·) hf)
  let C := ReeTag.G2.reeGamma K a
  letI : MulAction C (S ⧸ H) := MulAction.compHom (S ⧸ H) u.symm.toMonoidHom
  letI : FaithfulSMul C (S ⧸ H) := ⟨fun h => u.symm.injective
    (cosetAction_injective_of_simple H hh (Equiv.ext h))⟩
  have ht := size_bound hK' (S ⧸ H)
  rwa [hK] at ht

theorem growth (hf : 5 ≤ f) : (17 * quotientMassBound f)^24 < ((3^f:ℕ):ℚ)^16 := by
  by_cases h : 16 ≤ f
  · have he : (2^f:ℕ)^18 ≤ (3^f)^16 := by
      rw [pow_right_comm (2:ℕ),pow_right_comm (3:ℕ)]
      exact Nat.pow_le_pow_left (by decide) _
    exact (high_degree (t:=f) (q:=2^f) (z:=18) h (by omega) le_rfl le_rfl).trans_le
      (by exact_mod_cast he)
  · interval_cases f <;> decide +kernel

theorem case27 :
    verifiesTail (groupOrder (3^3) .ree * 3) 14
      [(2,3),(3,10),(7,1),(13,1),(19,1),(37,1)] = true := by decide +kernel

theorem repetition {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    {p : ℕ} (h : Actual N .ree p f) : CosetIndexRepetition G := by
  have he := (parameters h).1.2.2.2 (by decide)
  obtain ⟨hp,hf,hf'⟩ : p=3 ∧ 3 ≤ f ∧ f%2=1 := he
  subst p
  have hi := index h
  have ht : outer .ree (3^f) f = f := by simp [outer,automorphismFactor]
  by_cases hl : f=3
  · subst f
    have hd := (quotient_card_dvd_outer N hc).trans (outer_bound h)
    rw [ht] at hd
    exact extension_distinct_tail N (e:=1) Nat.prime_three hd
      (fun H hh => le_trans (by decide : 14 ≤ (3^3:ℕ)^2) (hi H hh))
      (by rw [(parameters h).2,pow_one]; exact verifiesTail_sound case27)
  refine via_power N hn hc h (a:=2) (r:=8) (d:=1) (by decide) (by decide)
    (order_bound .ree (by exact (show 2 ≤ (3:ℕ) by decide).trans (Nat.le_self_pow (by omega) _))) ?_ ?_
  · simpa using hi
  · simpa [ht] using growth (by omega : 5 ≤ f)

#print axioms index
#print axioms growth
#print axioms case27
#print axioms repetition
end HS.Classified.Ree
