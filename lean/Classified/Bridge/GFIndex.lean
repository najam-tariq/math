module

public import Bridge.LongG2
public import Bridge.LongF4
public import Bridge.RootG2
public import Bridge.RootF4
public import Bridge.EFields
import CFSG.LieType.Chevalley.OrdinaryExceptionalOuterTwoPart

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted Layers
open CFSG.Blueprint CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
set_option maxHeartbeats 1600000
set_option maxRecDepth 24576

variable {S : Type} [Group S] [IsSimpleGroup S] [Finite S] {p f : ℕ}

theorem g2_basic (h : Actual S .g2 p f) :
    ∀ H : Subgroup S, H ≠ ⊤ → (p^f)^2 ≤ H.index := by
  change ChevalleyExceptionalModel S .G2 p f at h
  refine frameLongG2.with_factors h.2 ?_
  exact fun K _ _ _ i => frameLongG2.long_factor i g2_test (longG2 i)

theorem f4_basic (h : Actual S .f4 p f) :
    ∀ H : Subgroup S, H ≠ ⊤ → (p^f)^5 ≤ H.index := by
  change ChevalleyExceptionalModel S .F4 p f at h
  refine frameLongF4.with_factors h.2 ?_
  exact fun K _ _ _ i => frameLongF4.long_factor i f4_test (longF4 i)

#print axioms g2_basic
#print axioms f4_basic

theorem g2_large (h : Actual S .g2 p f) (hp : p≠3) :
    ∀ H : Subgroup S, H ≠ ⊤ → (p^f)^3 ≤ H.index := by
  change ChevalleyExceptionalModel S .G2 p f at h
  refine frameG2.with_factors h.2 ?_
  intro K _ _ hK i
  haveI : CharP K p := finite_field_prime_power_characteristic h.1.1 h.1.2.1 hK
  apply frameG2.good i g2_test
  have h3 : ¬ p ∣ 3 := fun hc => hp ((Nat.prime_dvd_prime_iff_eq h.1.1 Nat.prime_three).mp hc)
  exact_mod_cast mt (CharP.cast_eq_zero_iff K p 3).mp h3

theorem f4_large (h : Actual S .f4 p f) (hp : p≠2) :
    ∀ H : Subgroup S, H ≠ ⊤ → (p^f)^8 ≤ H.index := by
  change ChevalleyExceptionalModel S .F4 p f at h
  refine frameF4.with_factors h.2 ?_
  intro K _ _ hK i
  apply frameF4.good i f4_test
  exact_mod_cast Quadratic.two_ne_zero_of_card_eq_odd_pow h.1.1 hK h.1.2.1 hp

#print axioms g2_large
#print axioms f4_large

end HS.Classified
