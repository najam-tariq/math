module

public import Witness.EvenTransport
public import Witness.EvenSocle
public import Witness.SymplecticBinaryAll

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section


variable {K : Type} [Field K] [Finite K] {d : ℕ}

theorem symplectic_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* Projective K d)
    (hd : 2≤d) (hex : d=2 → Nat.card K≠2)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  by_cases h : (2:K)=0
  · letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    by_cases h2 : Nat.card K=2
    · letI := Fintype.ofFinite K
      have hk : Fintype.card K=Fintype.card (ZMod 2) := by
        rw [ZMod.card,←Nat.card_eq_fintype_card,h2]
      exact BinarySp.psp_extension N (e.trans (projectiveChange d (FiniteField.ringEquivOfCardEq hk)))
        (by omega) hC
    have h4 : 4≤Nat.card K := by
      letI := Fintype.ofFinite K
      obtain ⟨j,_,hj⟩ := FiniteField.card K 2
      rw [←Nat.card_eq_fintype_card] at hj
      have hj2 : 2≤j.val := by
        have := j.pos
        by_contra! hn
        rw [show j.val=1 by omega,pow_one] at hj
        exact h2 hj
      rw [hj]
      exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj2
    exact even_socle N e h4 hd hC
  exact odd_socle N e h hd hC

/-- All finite projective symplectic socles in the simple range of type C,
including the graph automorphism case in rank two. -/
theorem symplectic_interval {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (e : S ≃* Projective K d) (hd : 2≤d) (hex : d=2 → Nat.card K≠2) :
    CosetIndexRepetition H := by
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply FieldGeometry.between_automorphisms H hH (FieldGeometry.conj_faithful hna)
  intro N hN i hC
  exact symplectic_socle N (i.trans e) hd hex hC

#print axioms symplectic_socle
#print axioms symplectic_interval

end
end HS.AlmostSimple.Polar
