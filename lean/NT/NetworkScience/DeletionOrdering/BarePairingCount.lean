import NT.NetworkScience.DeletionOrdering.PairBlockEquiv
import NT.NetworkScience.DeletionOrdering.WeightedMatchingLaw

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace Match

variable {A B : Type*} [Fintype A] [Fintype B]

abbrev Anchors (p : Bare A) := {a // anchor p a}

/-- Each unordered edge is paired with its two oriented stubs. -/
def pairCoordinates (p : Bare A) : Bool×Anchors p ≃ A :=
  (Equiv.boolProdEquivSum (Anchors p)).trans
    ((Equiv.sumCongr (Equiv.refl _) (anchorFlip p)).trans (Equiv.sumCompl (anchor p)))

@[simp] lemma pairCoordinates_false (p : Bare A) (a : Anchors p) :
    pairCoordinates p (false,a)=a.1 := rfl

@[simp] lemma pairCoordinates_true (p : Bare A) (a : Anchors p) :
    pairCoordinates p (true,a)=p.1 a.1 := rfl

lemma pairCoordinates_flip (p : Bare A) (z : Bool×Anchors p) :
    pairCoordinates p (PairBlocks.flip z)=p.1 (pairCoordinates p z) := by
  rcases z with ⟨b,a⟩
  cases b
  · rfl
  · exact (p.2.involutive a.1).symm

theorem card_twice_anchors (p : Bare A) : Fintype.card A=2*Fintype.card (Anchors p) := by
  rw [← Fintype.card_congr (pairCoordinates p),Fintype.card_prod,Fintype.card_bool]

def Conjugacy (p : Bare A) (q : Bare B) :=
  {e : A≃B // ∀ a, e (p.1 a)=q.1 (e a)}

instance (p : Bare A) (q : Bare B) : Fintype (Conjugacy p q) :=
  Fintype.ofFinite (Subtype _)

instance {X Y : Type*} [Fintype X] [Fintype Y] : Fintype (PairBlocks.Morphism X Y) :=
  Fintype.ofFinite (Subtype _)

def conjugacyBlocks (p : Bare A) (q : Bare B) : Conjugacy p q ≃ PairBlocks.Morphism (Anchors p) (Anchors q) := by
  apply Equiv.subtypeEquiv (Equiv.equivCongr (pairCoordinates p).symm (pairCoordinates q).symm)
  intro e
  constructor
  · intro h z
    apply (pairCoordinates q).injective
    change (pairCoordinates q) ((pairCoordinates q).symm (e ((pairCoordinates p) (PairBlocks.flip z)))) =
      (pairCoordinates q) (PairBlocks.flip ((pairCoordinates q).symm (e ((pairCoordinates p) z))))
    simp only [Equiv.apply_symm_apply,pairCoordinates_flip,h]
  · intro h a
    have he := congrArg (pairCoordinates q) (h ((pairCoordinates p).symm a))
    change (pairCoordinates q) ((pairCoordinates q).symm
      (e ((pairCoordinates p) (PairBlocks.flip ((pairCoordinates p).symm a))))) =
      (pairCoordinates q) (PairBlocks.flip ((pairCoordinates q).symm
        (e ((pairCoordinates p) ((pairCoordinates p).symm a))))) at he
    simpa only [Equiv.apply_symm_apply,pairCoordinates_flip] using he

theorem conjugacy_count (p q : Bare A) :
    Fintype.card (Conjugacy p q) =
      (Fintype.card (Anchors p))! * 2^(Fintype.card (Anchors p)) := by
  rw [Fintype.card_congr (conjugacyBlocks p q),
    Fintype.card_congr (PairBlocks.equivLabels (X := Anchors p) (Y := Anchors q)),Fintype.card_prod]
  have he : Fintype.card (Anchors p)=Fintype.card (Anchors q) := by
    have ha := card_twice_anchors p
    have hb := card_twice_anchors q
    omega
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he),Fintype.card_fun,Fintype.card_bool]

/-- The map from all stub relabelings to their conjugated one-type
matching. Every matching is in this orbit; the fiber count below
also records the multiplicity of the labeling. -/
def relabeledBare (p : Bare A) (e : Equiv.Perm A) : Bare A :=
  ⟨relabel e p.1,⟨fun a => by simpa using congrArg e (p.2.involutive (e.symm a)),
    fun a h => by
      apply p.2.noFixed (e.symm a)
      simpa using congrArg e.symm h⟩⟩

def bareFiberEquiv (p q : Bare A) :
    {e : Equiv.Perm A // relabeledBare p e=q} ≃ Conjugacy p q := by
  apply Equiv.subtypeEquivRight
  intro e
  constructor
  · intro h a
    have he := congrArg (fun q : Bare A => q.1 (e a)) h
    change e (p.1 (e.symm (e a)))=q.1 (e a) at he
    simpa only [Equiv.symm_apply_apply] using he
  · intro h
    apply Subtype.ext
    apply Equiv.ext
    intro a
    change e (p.1 (e.symm a))=q.1 a
    simpa only [Equiv.apply_symm_apply] using h (e.symm a)

/-- The number of fixed-point-free involutions on 2m labeled stubs
times 2^m m! is (2m)!. -/
theorem bare_count_mul (p : Bare A) :
    Fintype.card (Bare A)*((Fintype.card (Anchors p))!*2^(Fintype.card (Anchors p))) =
      (Fintype.card A)! := by
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (relabeledBare p))
  rw [Fintype.card_sigma,Fintype.card_perm] at he
  have hq (q : Bare A) :
      Fintype.card {e // relabeledBare p e=q} =
        (Fintype.card (Anchors p))!*2^(Fintype.card (Anchors p)) :=
    (Fintype.card_congr (bareFiberEquiv p q)).trans (conjugacy_count p q)
  simpa only [hq,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] using he

theorem bare_count_mul_even (p : Bare A) {m : ℕ} (hm : Fintype.card A=2*m) :
    Fintype.card (Bare A)*(2^m*m.factorial)=(2*m)! := by
  have hd : Fintype.card (Anchors p)=m := by have h := card_twice_anchors p; omega
  simpa only [hm,hd,mul_comm m.factorial] using bare_count_mul p

#print axioms conjugacy_count
#print axioms bare_count_mul_even

end Match
end
end Newman
