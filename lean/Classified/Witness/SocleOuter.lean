module

public import Witness.NormalExtension
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace HS.AlmostSimple

/-- Inner automorphisms are the range of the conjugation homomorphism. -/
def innerAut (S : Type*) [Group S] : Subgroup (MulAut S) :=
  MulAut.conj.range

instance innerAut_normal (S : Type*) [Group S] : (innerAut S).Normal where
  conj_mem a ha b := by
    obtain ⟨s,rfl⟩ := ha
    refine ⟨b s,?_⟩
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply]

def OuterAut (S : Type*) [Group S] := MulAut S ⧸ innerAut S

instance (S : Type*) [Group S] : Group (OuterAut S) :=
  inferInstanceAs (Group (MulAut S ⧸ innerAut S))

section

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- A trivial centralizer makes the action on the normal subgroup faithful. -/
theorem conjNormal_injective
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    Function.Injective (MulAut.conjNormal : G →* MulAut N) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro g hg
  apply (Subgroup.mem_bot).mpr
  apply hC g
  intro n
  have hg' : (MulAut.conjNormal : G →* MulAut N) g = 1 := hg
  have h := congrArg (fun a : MulAut N => ((a n : N) : G)) hg'
  change g * (n:G) * g⁻¹ = (n:G) at h
  show g * (n:G) = (n:G)*g
  calc
    g * (n:G) = (g * (n:G) * g⁻¹) * g := by simp [mul_assoc]
    _ = _ := congrArg (· * g) h

theorem conjNormal_on_socle (n : N) :
    (MulAut.conjNormal : G →* MulAut N) n = MulAut.conj n := by
  ext x
  rfl

/-- The action followed by the outer quotient kills exactly the socle,
provided that the centralizer of the socle is trivial. -/
def toOuterAut : G →* OuterAut N :=
  (QuotientGroup.mk' (innerAut N)).comp MulAut.conjNormal

theorem toOuterAut_ker
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    (toOuterAut N).ker = N := by
  ext g
  change (MulAut.conjNormal : G →* MulAut N) g ∈ (QuotientGroup.mk' (innerAut N)).ker ↔ g ∈ N
  rw [QuotientGroup.ker_mk']
  constructor
  · rintro ⟨n,hn⟩
    have he := (conjNormal_injective N hC) ((conjNormal_on_socle N n).trans hn)
    exact he ▸ n.property
  · intro hg
    exact ⟨⟨g,hg⟩,(conjNormal_on_socle N ⟨g,hg⟩).symm⟩

/-- The actual socle quotient embeds in the outer automorphism group. -/
noncomputable def quotientToOuterAut
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    (G ⧸ N) →* OuterAut N :=
  let e0 : (G ⧸ N) ≃* (G ⧸ (toOuterAut N).ker) :=
    QuotientGroup.congr N (toOuterAut N).ker (MulEquiv.refl G)
      (by simpa using (toOuterAut_ker N hC).symm)
  let e := e0.trans (QuotientGroup.quotientKerEquivRange (toOuterAut N))
  (toOuterAut N).range.subtype.comp e.toMonoidHom

theorem quotientToOuterAut_injective
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    Function.Injective (quotientToOuterAut N hC) := by
  unfold quotientToOuterAut
  exact Subtype.coe_injective.comp (MulEquiv.injective _)

theorem quotient_card_dvd_outer
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    Nat.card (G ⧸ N) ∣ Nat.card (OuterAut N) :=
  Subgroup.card_dvd_of_injective _ (quotientToOuterAut_injective N hC)

theorem quotient_solvable_of_outer
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) [Group.IsSolvable (OuterAut N)] :
    Group.IsSolvable (G ⧸ N) :=
  Group.isSolvable_of_isSolvable_injective (quotientToOuterAut_injective N hC)

end

#print axioms conjNormal_injective
#print axioms toOuterAut_ker
#print axioms quotient_card_dvd_outer
#print axioms quotient_solvable_of_outer

end HS.AlmostSimple
