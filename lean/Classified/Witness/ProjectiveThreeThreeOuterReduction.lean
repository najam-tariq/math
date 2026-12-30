module

public import Witness.ProjectiveThreeThreeSimple
public import Witness.ProjectiveThreeTwoOuter

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

/-- A two-row normal form for pairs of generator images, up to simultaneous
inner conjugation. This is the remaining group-specific premise. -/
def ThreeThreePairForms (A B : Fin 2 → SLThreeThree) : Prop :=
  ∀ f : MulAut SLThreeThree, ∃ (i : Fin 2) (g : SLThreeThree),
    (MulAut.conj g * f) slThreeThreeSinger = A i ∧
    (MulAut.conj g * f) slThreeThreeTransvection = B i

theorem slThreeThree_outer_card_dvd_two_of_pair_forms {A B} (h : ThreeThreePairForms A B) :
    Nat.card (OuterAut SLThreeThree) ∣ 2 := by
  classical
  let q := QuotientGroup.mk' (innerAut SLThreeThree)
  have hSurj : Function.Surjective q := QuotientGroup.mk'_surjective _
  choose rep hrep using hSurj
  unfold ThreeThreePairForms at h
  choose k s hA hB using h
  have hTrivial (x : SLThreeThree) : q (MulAut.conj x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let code (x : OuterAut SLThreeThree) : Fin 2 := k (rep x)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he : MulAut.conj (s (rep x)) * rep x = MulAut.conj (s (rep y)) * rep y := by
      apply MulEquiv.toMonoidHom_injective
      apply slThreeThree_hom_ext_of_pair
      · exact (hA _).trans ((congrArg A hxy).trans (hA _).symm)
      · exact (hB _).trans ((congrArg B hxy).trans (hB _).symm)
    exact (hrep x).symm.trans ((show q (rep x) = q (rep y) by
      simpa only [map_mul,hTrivial,one_mul] using congrArg q he).trans (hrep y))
  letI : Finite (OuterAut SLThreeThree) := Finite.of_injective code hinj
  have hle := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fin] at hle
  have hp : 0 < Nat.card (OuterAut SLThreeThree) := Nat.card_pos
  have hc : Nat.card (OuterAut SLThreeThree) = 1 ∨ Nat.card (OuterAut SLThreeThree) = 2 := by omega
  rcases hc with h₁ | h₂
  · simpa only [h₁] using (one_dvd (2 : ℕ))
  · simpa only [h₂] using (dvd_refl (2 : ℕ))

theorem pslThreeThree_almostSimple_of_pair_forms {A B} (h : ThreeThreePairForms A B)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* PSL(3,ZMod 3))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G := by
  apply pslThreeThree_extension_of_identification N e
  have hOuter : Nat.card (OuterAut N) = Nat.card (OuterAut SLThreeThree) :=
    Nat.card_congr (outerAutCongr (e.trans pslThreeThreeEquivSL)).toEquiv
  have hq := quotient_card_dvd_outer N hC
  rw [hOuter] at hq
  exact hq.trans (slThreeThree_outer_card_dvd_two_of_pair_forms h)

#print axioms slThreeThree_outer_card_dvd_two_of_pair_forms
#print axioms pslThreeThree_almostSimple_of_pair_forms

end HS.AlmostSimple
