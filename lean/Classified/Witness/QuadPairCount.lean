module

public import Witness.QuadNearTravel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


abbrev Edges := {z : Singular Q × E // Adj Q z.1.val z.2}

abbrev FlatPair (W : Submodule K E) :=
  {z : Edges Q // z.val.1.val∈W ∧ z.val.2∈W}

abbrev rawPair (W : Submodule K E) :=
  {z : {x : W // x≠0} × W // ¬∃ c : K, z.2=c • z.1.val}

def pairEquivalence (W : Submodule K E) (hw : ∀ x∈W, Q x=0) :
    rawPair W ≃ FlatPair Q W := by
  let j : rawPair W → FlatPair Q W := fun z => by
    let x := z.val.1.val
    let y := z.val.2
    have hx := hw _ x.property
    have hy := hw _ y.property
    refine ⟨⟨(⟨x.val,hx,fun e => z.val.1.property (Subtype.ext e)⟩,y.val),hy,?_,?_⟩,
      x.property,y.property⟩
    · change polar Q x.val y.val=0
      rw [polar,hw _ (W.add_mem x.property y.property),hx,hy,sub_zero,sub_zero]
    rintro ⟨a,ha⟩
    exact z.property ⟨a,Subtype.ext ha⟩
  let k : FlatPair Q W → rawPair W := fun z => by
    refine ⟨(⟨⟨z.val.val.1.val,z.property.1⟩,fun e =>
      z.val.val.1.property.2 (congrArg Subtype.val e)⟩,⟨z.val.val.2,z.property.2⟩),?_⟩
    rintro ⟨a,ha⟩
    exact z.val.property.2.2 ⟨a,congrArg Subtype.val ha⟩
  exact ⟨j,k,fun _ => rfl,fun _ => rfl⟩

variable [Finite E] [Finite K]

theorem complement_count {X : Type} [Finite X] (P : X → Prop) :
    Nat.card {x // ¬P x}=Nat.card X-Nat.card {x // P x} := by
  classical
  rw [←Nat.card_congr (Equiv.sumCompl P),Nat.card_sum,Nat.add_sub_cancel_left]

omit [Finite K] in
theorem raw_count (W : Submodule K E) :
    Nat.card (rawPair W)=(Nat.card W-1)*(Nat.card W-Nat.card K) := by
  have hn : Nat.card {x : W // x≠0}=Nat.card W-1 := by
    haveI : Unique {x : W // x=0} := ⟨⟨⟨0,rfl⟩⟩,fun x => Subtype.ext x.property⟩
    exact (complement_count (fun x : W => x=0)).trans (by rw [show Nat.card {x : W // x=0}=1 from Nat.card_unique])
  rw [←hn]
  apply BinarySp.card_relation (fun x : {x : W // x≠0} => fun y => ¬∃ c : K, y=c • x.val)
  intro x
  let f : K → W := fun c => c • x.val
  let e := Equiv.ofInjective f (smul_left_injective K x.property)
  rw [complement_count]
  congr 1
  exact Nat.card_congr (show {y : W // ∃ c : K, y=c • x.val} ≃ K from
    (Equiv.subtypeEquivRight (fun y => show (∃ c : K, y=c • x.val) ↔ y∈Set.range f from
      exists_congr fun _ => eq_comm)).trans e.symm)

theorem pair_count (hr : Regular Q) :
    Nat.card (Edges (plane Q))=Nat.card (Singular (plane Q))*
      (Nat.card K*Nat.card (Singular Q)) :=
  BinarySp.card_relation (fun x : Singular (plane Q) => Adj (plane Q) x.val) _ (near_count Q hr)

#print axioms pair_count
#print axioms pairEquivalence
#print axioms raw_count

end
end HS.AlmostSimple.Quadratic
