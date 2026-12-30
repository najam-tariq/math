import NT.Combinatorics.ComparableSorting.BalancedComparison
import NT.Combinatorics.ComparableSorting.Relabel
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] [PartialOrder A]

def compSetoid (h : IsTrans A (Comparable (A:=A))) : Setoid A where
  r := Comparable
  iseqv := ⟨fun _ => Or.inl le_rfl, fun h => h.symm,fun hab hbc => h.trans _ _ _ hab hbc⟩

abbrev CompIndex (h : IsTrans A (Comparable (A:=A))) := Quotient (compSetoid h)

def compClass (h : IsTrans A (Comparable (A:=A))) (a : A) : CompIndex h :=
  Quotient.mk _ a

abbrev ChainFiber (h : IsTrans A (Comparable (A:=A))) (z : CompIndex h) :=
  {a : A // compClass h a=z}

instance (h : IsTrans A (Comparable (A:=A))) : Fintype (CompIndex h) := Fintype.ofFinite _
instance (h : IsTrans A (Comparable (A:=A))) : DecidableEq (CompIndex h) := Classical.decEq _
instance (h : IsTrans A (Comparable (A:=A))) (z : CompIndex h) : Fintype (ChainFiber h z) :=
  Fintype.ofFinite _

noncomputable instance (h : IsTrans A (Comparable (A:=A))) (z : CompIndex h) :
    LinearOrder (ChainFiber h z) :=
  { (inferInstance : PartialOrder (ChainFiber h z)) with
    le_total := fun x y => by
      have hxy : compClass h x.val=compClass h y.val := x.property.trans y.property.symm
      exact Quotient.exact hxy
    toDecidableLE := Classical.decRel _ }

def componentSize (h : IsTrans A (Comparable (A:=A))) (z : CompIndex h) : ℕ :=
  Fintype.card (ChainFiber h z)

theorem componentSize_pos (h : IsTrans A (Comparable (A:=A))) (z : CompIndex h) :
    0<componentSize h z := by
  letI : Nonempty (ChainFiber h z) := ⟨⟨z.out,Quotient.out_eq z⟩⟩
  exact Fintype.card_pos

private def componentOrder (h : IsTrans A (Comparable (A:=A))) (z : CompIndex h) :
    Fin (componentSize h z) ≃o ChainFiber h z :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- Transitive reflexive comparability decomposes the actual order into
a disjoint union of finite chains, with one chain per comparability class. -/
def componentsOrderIso (h : IsTrans A (Comparable (A:=A))) : Chains (componentSize h) ≃o A :=
  { toEquiv := (Equiv.sigmaCongrRight (fun z => (componentOrder h z).toEquiv)).trans
      (Equiv.sigmaFiberEquiv (compClass h))
    map_rel_iff' := by
      rintro ⟨i,u⟩ ⟨j,v⟩
      let x := componentOrder h i u
      let y := componentOrder h j v
      change x.val≤y.val ↔ (⟨i,u⟩ : Chains (componentSize h))≤⟨j,v⟩
      constructor
      · intro hxy
        have hc : compClass h x.val=compClass h y.val := Quotient.sound (Or.inl hxy)
        have hi : i=j := x.property.symm.trans (hc.trans y.property)
        subst j
        exact Sigma.mk_le_mk_iff.mpr ((componentOrder h i).le_iff_le.mp hxy)
      · intro hs
        have hi := (Sigma.le_def.mp hs).choose
        change i=j at hi
        subst j
        have huv : u≤v :=
          (Sigma.mk_le_mk_iff (α:=fun k : CompIndex h => Fin (componentSize h k)) (i:=i)).mp hs
        exact (componentOrder h i).le_iff_le.mpr huv }

#print axioms componentsOrderIso

end
end ComparableSorting
