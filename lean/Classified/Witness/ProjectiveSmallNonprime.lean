module

public import Witness.ProjectiveSixtyFour
public import Witness.ProjectiveNine
public import Witness.ProjectiveFour

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

private def specialLinearTwoCongr {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    SL(2,K) ≃* SL(2,L) where
  toFun := Matrix.SpecialLinearGroup.map e.toRingHom
  invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  left_inv g := Subtype.ext (by ext i j; exact e.symm_apply_apply (g.val i j))
  right_inv g := Subtype.ext (by ext i j; exact e.apply_symm_apply (g.val i j))
  map_mul' := map_mul (Matrix.SpecialLinearGroup.map e.toRingHom)

private theorem map_center_of_mulEquiv {S T : Type*} [Group S] [Group T] (e : S ≃* T) :
    (Subgroup.center S).map e.toMonoidHom = Subgroup.center T := by
  have hc (g : S) : g ∈ Subgroup.center S ↔ e g ∈ Subgroup.center T := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h y
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [← map_mul,← map_mul,h]
    · intro h y
      apply e.injective
      simpa only [map_mul] using h (e y)
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hc x).mp hx
  · intro hg
    obtain ⟨x,rfl⟩ := e.surjective g
    exact ⟨x,(hc x).mpr hg,rfl⟩

/-- A field isomorphism induces an isomorphism of the literal matrix
groups and hence of their quotients by the actual centers. -/
def projectiveTwoCongr {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    PSL(2,K) ≃* PSL(2,L) :=
  QuotientGroup.congr _ _ (specialLinearTwoCongr e) (map_center_of_mulEquiv (specialLinearTwoCongr e))

private theorem eq_prime_of_prime_dvd_pow {p r f : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hd : r ∣ p^f) : p = r := by
  rcases (Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hd) with h | h
  · exact (hr.ne_one h).elim
  · exact h.symm

/-- Complete Herzog–Schönheim extension result for the rank-two socle
over every nonprime finite field of order below 4096. It covers the two
alternating identifications, all 36 certified rows, and the field of 64
elements by its separate characteristic-two obstruction. -/
theorem pslTwo_nonprime_extension_below4096
    {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hPow : Nat.card K = p^f) (hf : 2 ≤ f) (hLt : Nat.card K < 4096)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  rcases primePowerCombinedScope_below4096 (Fact.out : Nat.Prime p) hf (hPow ▸ hLt) with
    ⟨r,hr,hrp,hrf⟩ | hr
  · letI : CharP K r.prime := hrp.symm ▸ (inferInstance : CharP K p)
    have hK : Nat.card K = r.fieldOrder := by
      rw [ProjectivePowerRow.fieldOrder,hrp,hrf]
      exact hPow
    rcases List.mem_append.mp hr with hm | hm
    · exact projectivePowerRows_extension r hm hK N e hC
    · exact projectiveResidualRows_extension r hm hK N e hC
  · have hSmall : Nat.card K = 4 ∨ Nat.card K = 9 ∨ Nat.card K = 64 := by
      simpa [combinedPrimePowerResidualOrders,← hPow] using hr
    rcases hSmall with h4 | h9 | h64
    · exact alternatingFive_extension_of_socle N
        (e.trans (pslTwo_equiv_alternatingFive_of_card_four K h4)) hC
    · have hp3 := eq_prime_of_prime_dvd_pow (Fact.out : Nat.Prime p) Nat.prime_three
        (by rw [← hPow,h9]; decide)
      letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      letI : CharP K 3 := hp3 ▸ (inferInstance : CharP K p)
      letI : Algebra (ZMod 3) K := ZMod.algebra K 3
      letI : Fintype K := Fintype.ofFinite K
      letI : Fintype FieldNine := Fintype.ofFinite FieldNine
      have he : Fintype.card K = Fintype.card FieldNine := by
        rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,h9,fieldNine_card]
      let u := FiniteField.algEquivOfCardEq 3 he
      exact pslTwoNine_extension_of_socle N (e.trans (projectiveTwoCongr u.toRingEquiv)) hC
    · have hp2 := eq_prime_of_prime_dvd_pow (Fact.out : Nat.Prime p) Nat.prime_two
        (by rw [← hPow,h64]; decide)
      letI : CharP K 2 := hp2 ▸ (inferInstance : CharP K p)
      exact pslSixtyFour_extension h64 N e hC

#print axioms projectiveTwoCongr
#print axioms pslTwo_nonprime_extension_below4096

end HS.AlmostSimple.RankTwo
