module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace HS.AlmostSimple.FiniteFieldOrbitCount

variable {q : ℕ} [Fact q.Prime]
variable {V α : Type*} [AddCommGroup V] [Module (ZMod q) V] [Finite V] [AddAction V α]

def stabilizerSpace (a : α) : Submodule (ZMod q) V :=
  AddSubgroup.toZModSubmodule q (AddAction.stabilizer V a)

theorem stabilizerSpace_vadd (u : V) (a : α) : stabilizerSpace (q:=q) (V:=V) (u +ᵥ a) = stabilizerSpace (q:=q) (V:=V) a := by
  ext x
  change (x+ᵥ(u+ᵥa)=u+ᵥa) ↔ x+ᵥa=a
  rw [← add_vadd,add_comm x u,add_vadd]
  exact (AddAction.injective u).eq_iff

def visibleDual : Set (Module.Dual (ZMod q) V) :=
  {f | f≠0 ∧ ∃ a : α, f∈(stabilizerSpace (q:=q) (V:=V) a).dualAnnihilator}

private abbrev Orbits := AddAction.orbitRel.Quotient V α

private theorem represented (a : α) :
    ∃ o : Orbits (V:=V) (α:=α), stabilizerSpace (q:=q) (V:=V) a=stabilizerSpace (q:=q) (V:=V) o.out := by
  let o : Orbits (V:=V) (α:=α) := Quotient.mk _ a
  have hq : Quotient.mk (AddAction.orbitRel V α) o.out = Quotient.mk (AddAction.orbitRel V α) a :=
    Quotient.out_eq o
  have hmem : o.out ∈ AddAction.orbit V a := AddAction.orbitRel_apply.mp (Quotient.exact hq)
  obtain ⟨v,hv⟩ := hmem
  exact ⟨o,by rw [← hv,stabilizerSpace_vadd]⟩

private noncomputable def orbitDualEquiv (o : Orbits (V:=V) (α:=α)) :
    (V ⧸ AddAction.stabilizer V o.out) ≃ ↥(stabilizerSpace (q:=q) (V:=V) o.out).dualAnnihilator := by
  let W := stabilizerSpace (q:=q) (V:=V) o.out
  change (V ⧸ W) ≃ ↥W.dualAnnihilator
  exact (((Module.Free.chooseBasis (ZMod q) (V ⧸ W)).toDualEquiv).trans
    (Submodule.dualQuotEquivDualAnnihilator W)).toEquiv

/-- The nonzero characters visible on an elementary abelian permutation
action are fewer than the acted-on points. The class formula counts full
dual annihilators of orbit stabilizers, and their zeros leave strict slack. -/
theorem visibleDual_ncard_lt [Finite α] [Nonempty α] :
    (visibleDual (q:=q) (V:=V) (α:=α)).ncard < Nat.card α := by
  classical
  let D := visibleDual (q:=q) (V:=V) (α:=α)
  let O := Orbits (V:=V) (α:=α)
  let S := Σ o : O, ↥(stabilizerSpace (q:=q) (V:=V) o.out).dualAnnihilator
  have hr (f : D) : ∃ o : O, f.val ∈ (stabilizerSpace (q:=q) (V:=V) o.out).dualAnnihilator := by
    obtain ⟨a,ha⟩ := f.property.2
    obtain ⟨o,ho⟩ := represented (q:=q) (V:=V) a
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
  letI : Finite (Module.Dual (ZMod q) V) :=
    Finite.of_injective (fun z : Module.Dual (ZMod q) V => (z : V → (ZMod q))) DFunLike.coe_injective
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite S
  have hl := Fintype.card_lt_of_injective_of_notMem e hi hn
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hl
  have he : Nat.card α = Nat.card S := Nat.card_congr
    ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer V α).trans
      (Equiv.sigmaCongrRight (orbitDualEquiv (q:=q) (V:=V) (α:=α))))
  exact he ▸ hl

open scoped BigOperators

/-- If each orbit stabilizer has at most q annihilating characters, the
nonzero visible characters number at most (q-1)/q of the action degree. -/
theorem visibleDual_weight_bound [Finite α]
    (hAnn : ∀ x : α, Nat.card (stabilizerSpace (q:=q) (V:=V) x).dualAnnihilator ≤ q) :
    q * (visibleDual (q:=q) (V:=V) (α:=α)).ncard ≤ (q-1) * Nat.card α := by
  classical
  let D := visibleDual (q:=q) (V:=V) (α:=α)
  let O := Orbits (V:=V) (α:=α)
  let A (o : O) := ↥(stabilizerSpace (q:=q) (V:=V) o.out).dualAnnihilator
  let U (o : O) := {f : A o // f≠0}
  let S := Σ o : O, A o
  let S' := Σ o : O, U o
  have hr (f : D) : ∃ o : O, f.val ∈ (stabilizerSpace (q:=q) (V:=V) o.out).dualAnnihilator := by
    obtain ⟨x,hx⟩ := f.property.2
    obtain ⟨o,ho⟩ := represented (q:=q) (V:=V) x
    exact ⟨o,ho ▸ hx⟩
  choose branch hb using hr
  let e (f : D) : S' := ⟨branch f,⟨⟨f.val,hb f⟩,fun h =>
    f.property.1 (congrArg Subtype.val h)⟩⟩
  have hi : Function.Injective e := by
    intro f g he
    exact Subtype.ext (congrArg (fun z : S' => z.2.val.val) he)
  letI : Finite (Module.Dual (ZMod q) V) :=
    Finite.of_injective (fun z : Module.Dual (ZMod q) V => (z : V → ZMod q)) DFunLike.coe_injective
  letI : Fintype O := Fintype.ofFinite O
  letI (o : O) : Fintype (A o) := Fintype.ofFinite _
  letI (o : O) : Fintype (U o) := inferInstanceAs (Fintype {f : A o // f≠0})
  letI : Fintype S := inferInstanceAs (Fintype (Σ o : O, A o))
  letI : Fintype S' := inferInstanceAs (Fintype (Σ o : O, U o))
  have hS : Nat.card α=Fintype.card S := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer V α).trans
      (Equiv.sigmaCongrRight (orbitDualEquiv (q:=q) (V:=V) (α:=α))))
  have hD : D.ncard≤Fintype.card S' := by
    rw [← Nat.card_coe_set_eq,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective e hi
  have hbnd (o : O) : q*Fintype.card (U o)≤(q-1)*Fintype.card (A o) := by
    haveI : Unique {x : A o // x=0} :=
      { default := ⟨0,rfl⟩, uniq := fun x => Subtype.ext x.property }
    have hzero : Fintype.card {x : A o // x=0}=1 := Fintype.card_unique
    have hle : Fintype.card (A o) ≤ q := by
      rw [← Nat.card_eq_fintype_card]; exact hAnn o.out
    change q*Fintype.card {x : A o // x≠0}≤_
    rw [Fintype.card_subtype_compl,hzero,Nat.mul_sub,Nat.sub_mul,Nat.mul_one,Nat.one_mul]
    exact Nat.sub_le_sub_left hle _
  calc
    q*D.ncard ≤ q*Fintype.card S' := Nat.mul_le_mul_left _ hD
    _ = ∑ o : O, q*Fintype.card (U o) := by
      change q*Fintype.card (Σ o : O, U o)=_
      rw [Fintype.card_sigma,Finset.mul_sum]
    _ ≤ ∑ o : O, (q-1)*Fintype.card (A o) := Finset.sum_le_sum (fun o _ => hbnd o)
    _ = (q-1)*Fintype.card S := by
      change _ = (q-1)*Fintype.card (Σ o : O, A o)
      rw [Fintype.card_sigma,Finset.mul_sum]
    _ = (q-1)*Nat.card α := by rw [hS]

#print axioms visibleDual_ncard_lt
#print axioms visibleDual_weight_bound
end HS.AlmostSimple.FiniteFieldOrbitCount
