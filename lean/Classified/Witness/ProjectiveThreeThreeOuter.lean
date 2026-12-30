module

public import Witness.ProjectiveThreeThreeOuterReduction
public import Witness.ProjectiveThreeThreePairRows
public import Witness.ProjectiveThreeThreeGraph

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

open ThreeThreePairRows

/-- Every automorphism image of the generating pair is simultaneously
inner-conjugate to one of the two checked rows. -/
theorem slThreeThree_pair_forms : ThreeThreePairForms first (fun _ => second) := by
  intro f
  obtain ⟨h13,hne,h3,h7,h8,h8'⟩ := slThreeThree_pair_power_relations
  have ha13 : (f slThreeThreeSinger)^13 = 1 := by
    simpa only [map_pow,map_one] using congrArg f h13
  have hane : f slThreeThreeSinger ≠ 1 := by
    intro h
    exact hne (f.injective (h.trans (map_one f).symm))
  obtain ⟨a,b,t,ht⟩ := slThreeThree_order_thirteen_companion _ ha13 hane
  let φ : MulAut SLThreeThree := MulAut.conj t⁻¹ * f
  have ha : φ slThreeThreeSinger = slThreeThreeCompanion a b := by
    simpa [φ,MulAut.mul_apply,MulAut.conj_apply] using ht
  let B := φ slThreeThreeTransvection
  have hc13 : (slThreeThreeCompanion a b)^13 = 1 := by
    simpa only [map_pow,map_one,ha] using congrArg φ h13
  have hc3 : B^3 = 1 := by simpa only [B,map_pow,map_one] using congrArg φ h3
  have hc7 : ((slThreeThreeCompanion a b)^7*B)^3 = 1 := by
    simpa only [B,map_pow,map_mul,map_one,ha] using congrArg φ h7
  have hc8 : ((slThreeThreeCompanion a b)^8*B)^4 = 1 := by
    simpa only [B,map_pow,map_mul,map_one,ha] using congrArg φ h8
  have hc8' : ((slThreeThreeCompanion a b)^8*B)^2 ≠ 1 := by
    intro h
    apply h8'
    apply φ.injective
    simpa only [B,map_pow,map_mul,map_one,ha] using h
  obtain ⟨j,n,hA,hB⟩ := normalizedPair a b B hc13 hc3 hc7 hc8 hc8'
  let u := (first j)^n.val
  have hφ : MulAut.conj (u⁻¹*t⁻¹)*f = MulAut.conj u⁻¹ * φ := by simp [φ,map_mul,mul_assoc]
  refine ⟨j,u⁻¹*t⁻¹,?_ ,?_⟩
  · rw [hφ,MulAut.mul_apply,ha,hA,MulAut.conj_apply]
    have hc : Commute u (first j) := (Commute.refl (first j)).pow_left n.val
    rw [inv_inv,hc.inv_left.eq,mul_assoc,inv_mul_cancel,mul_one]
  · rw [hφ,MulAut.mul_apply,show φ slThreeThreeTransvection=B by rfl,hB,firstPower_inner]
    change (MulAut.conj u⁻¹) ((MulAut.conj u) second) = second
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl

theorem pslThreeThree_outer_card_dvd_two : Nat.card (OuterAut (PSL(3,ZMod 3))) ∣ 2 := by
  rw [Nat.card_congr (outerAutCongr pslThreeThreeEquivSL).toEquiv]
  exact slThreeThree_outer_card_dvd_two_of_pair_forms slThreeThree_pair_forms

theorem pslThreeThree_outer_card : Nat.card (OuterAut (PSL(3,ZMod 3))) = 2 := by
  rw [Nat.card_congr (outerAutCongr pslThreeThreeEquivSL).toEquiv]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
      (slThreeThree_outer_card_dvd_two_of_pair_forms slThreeThree_pair_forms) with ho | ho
  · obtain ⟨x,y,hxy⟩ := slThreeThree_outer_nontrivial.exists_pair_ne
    exact (hxy ((Nat.card_eq_one_iff_unique.mp ho).1.elim x y)).elim
  · exact ho

/-- The unconditional almost-simple socle case for the actual PSL₃(3). -/
theorem pslThreeThree_almostSimple_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(3,ZMod 3))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G :=
  pslThreeThree_almostSimple_of_pair_forms slThreeThree_pair_forms N e hC

#print axioms slThreeThree_pair_forms
#print axioms pslThreeThree_outer_card_dvd_two
#print axioms pslThreeThree_outer_card
#print axioms pslThreeThree_almostSimple_extension

end HS.AlmostSimple
