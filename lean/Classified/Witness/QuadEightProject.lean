module

public import Witness.QuadEightFull
public import Witness.AlternatingAllDegrees
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

@[expose] public section

open Matrix Equiv
namespace HS.AlmostSimple.Quadratic.Eight
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)


variable [Finite K] [Finite E]

def derivedEquiv (hk : Nat.card K=2) (hs : Module.finrank K E=0) (ha : Q.Anisotropic) :
    commutator (orth (form Q 3)) ≃* alternatingGroup Label := by
  let e := (groupEquiv Q hk hs ha).symm
  refine (e.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  change (commutator (orth (form Q 3))).map e.toMonoidHom=_
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr (show Function.Surjective e.toMonoidHom from e.surjective)]
  exact alternatingGroup.commutator_perm_eq (by rw [Nat.card_eq_fintype_card]; decide)

def projectiveEquiv (hk : Nat.card K=2) (hs : Module.finrank K E=0) (ha : Q.Anisotropic) :
    POmega Q 3 ≃* alternatingGroup Label := by
  let e := derivedEquiv Q hk hs ha
  have hc : Subgroup.center (commutator (orth (form Q 3)))=⊥ := by
    apply bot_unique
    intro g hg
    have hh : e g ∈ Subgroup.center (alternatingGroup Label) := (Subgroup.centerCongr e ⟨g,hg⟩).property
    rw [alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; decide),Subgroup.mem_bot] at hh
    exact Subgroup.mem_bot.mpr (e.injective (hh.trans (map_one _).symm))
  exact ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).trans e

theorem extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* POmega Q 3) (hk : Nat.card K=2) (hs : Module.finrank K E=0) (ha : Q.Anisotropic)
    (hC : ∀ g : G, (∀ x : N, Commute g (x:G)) → g=1) : CosetIndexRepetition G :=
  alternating_extension_of_socle_all (n:=8) (by decide) N (e.trans (projectiveEquiv Q hk hs ha)) hC

#print axioms projectiveEquiv
#print axioms extension

end
end HS.AlmostSimple.Quadratic.Eight
