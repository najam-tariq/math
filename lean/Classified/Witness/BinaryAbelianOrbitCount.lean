module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace HS.AlmostSimple.BinaryOrbitCount

abbrev K := ZMod 2
variable {V α : Type*} [AddCommGroup V] [Module K V] [Finite V] [AddAction V α]

def stabilizerSpace (a : α) : Submodule K V :=
  AddSubgroup.toZModSubmodule 2 (AddAction.stabilizer V a)

theorem stabilizerSpace_vadd (u : V) (a : α) : stabilizerSpace (V:=V) (u +ᵥ a) = stabilizerSpace (V:=V) a := by
  ext x
  change (x+ᵥ(u+ᵥa)=u+ᵥa) ↔ x+ᵥa=a
  rw [← add_vadd,add_comm x u,add_vadd]
  exact (AddAction.injective u).eq_iff

def visibleDual : Set (Module.Dual K V) :=
  {f | f≠0 ∧ ∃ a : α, f∈(stabilizerSpace (V:=V) a).dualAnnihilator}

private abbrev Orbits := AddAction.orbitRel.Quotient V α

private theorem represented (a : α) :
    ∃ o : Orbits (V:=V) (α:=α), stabilizerSpace (V:=V) a=stabilizerSpace (V:=V) o.out := by
  let o : Orbits (V:=V) (α:=α) := Quotient.mk _ a
  have hq : Quotient.mk (AddAction.orbitRel V α) o.out = Quotient.mk (AddAction.orbitRel V α) a :=
    Quotient.out_eq o
  have hmem : o.out ∈ AddAction.orbit V a := AddAction.orbitRel_apply.mp (Quotient.exact hq)
  obtain ⟨v,hv⟩ := hmem
  exact ⟨o,by rw [← hv,stabilizerSpace_vadd]⟩

private noncomputable def orbitDualEquiv (o : Orbits (V:=V) (α:=α)) :
    (V ⧸ AddAction.stabilizer V o.out) ≃ ↥(stabilizerSpace (V:=V) o.out).dualAnnihilator := by
  let W := stabilizerSpace (V:=V) o.out
  change (V ⧸ W) ≃ ↥W.dualAnnihilator
  exact (((Module.Free.chooseBasis K (V ⧸ W)).toDualEquiv).trans
    (Submodule.dualQuotEquivDualAnnihilator W)).toEquiv

/-- The nonzero characters visible on an elementary abelian permutation
action are fewer than the acted-on points. The class formula counts full
dual annihilators of orbit stabilizers, and their zeros leave strict slack. -/
theorem visibleDual_ncard_lt [Finite α] [Nonempty α] :
    (visibleDual (V:=V) (α:=α)).ncard < Nat.card α := by
  classical
  let D := visibleDual (V:=V) (α:=α)
  let O := Orbits (V:=V) (α:=α)
  let S := Σ o : O, ↥(stabilizerSpace (V:=V) o.out).dualAnnihilator
  have hr (f : D) : ∃ o : O, f.val ∈ (stabilizerSpace (V:=V) o.out).dualAnnihilator := by
    obtain ⟨a,ha⟩ := f.property.2
    obtain ⟨o,ho⟩ := represented (V:=V) a
    exact ⟨o,ho ▸ ha⟩
  choose branch hb using hr
  let e (f : D) : S := ⟨branch f,⟨f.val,hb f⟩⟩
  have hi : Function.Injective e := by
    intro f g he
    exact Subtype.ext (congrArg (fun q : S => q.2.val) he)
  let o : O := Quotient.mk _ (Classical.arbitrary α)
  let zero : S := ⟨o,0⟩
  have hn : zero ∉ Set.range e := by
    rintro ⟨f,hf⟩
    exact f.property.1 (congrArg (fun q : S => q.2.val) hf)
  letI : Finite (Module.Dual K V) :=
    Finite.of_injective (fun z : Module.Dual K V => (z : V → K)) DFunLike.coe_injective
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite S
  have hl := Fintype.card_lt_of_injective_of_notMem e hi hn
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hl
  have he : Nat.card α = Nat.card S := Nat.card_congr
    ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer V α).trans
      (Equiv.sigmaCongrRight (orbitDualEquiv (V:=V) (α:=α))))
  exact he ▸ hl

#print axioms visibleDual_ncard_lt
end HS.AlmostSimple.BinaryOrbitCount
