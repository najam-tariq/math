module

public import Witness.SymplecticMoves
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

theorem card_fibers {A C : Type} [Finite A] [Finite C] (f : A → C) (m : ℕ)
    (h : ∀ y, Nat.card {x // f x=y}=m) : Nat.card A=Nat.card C*m := by
  classical
  letI := Fintype.ofFinite C
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem card_relation {A C : Type} [Finite A] [Finite C] (R : A → C → Prop) (m : ℕ)
    (h : ∀ x, Nat.card {y // R x y}=m) :
    Nat.card {z : A × C // R z.1 z.2} = Nat.card A*m := by
  apply card_fibers (fun z => z.val.1)
  intro x
  let e : {z : {p : A × C // R p.1 p.2} // z.val.1=x} ≃ {y // R x y} :=
    { toFun z := ⟨z.val.val.2, (congrArg (fun a => R a z.val.val.2) z.property).mp z.val.property⟩
      invFun y := ⟨⟨(x,y.val),y.property⟩,rfl⟩
      left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
      right_inv _ := rfl }
  exact (Nat.card_congr e).trans (h x)

theorem incidence {A C : Type} [Finite A] [Finite C] (R : A → C → Prop) (m : ℕ)
    (ha : ∀ x, Nat.card {y // R x y}=m)
    (hc : ∀ y z, Nat.card {x // R x y}=Nat.card {x // R x z}) :
    Nat.card C ∣ Nat.card A*m := by
  classical
  rw [←card_relation R m ha]
  let e : {z : A × C // R z.1 z.2} ≃ {z : C × A // R z.2 z.1} :=
    { toFun z := ⟨z.val.swap,z.property⟩
      invFun z := ⟨z.val.swap,z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e]
  cases isEmpty_or_nonempty C with
  | inl h =>
    haveI : IsEmpty {z : C × A // R z.2 z.1} := ⟨fun z => h.false z.val.1⟩
    simp
  | inr h =>
    obtain ⟨y⟩ := h
    exact ⟨_,card_relation (fun z x => R x z) _ (fun z => hc z y)⟩

theorem card_linear {W : Type} [AddCommGroup W] [Module F W] [Finite V]
    (l : V →ₗ[F] W) : Nat.card V = Nat.card (LinearMap.range l) * Nat.card (LinearMap.ker l) := by
  have he := l.finrank_range_add_finrank_ker
  rw [Module.natCard_eq_pow_finrank (K:=F) (V:=V),
    Module.natCard_eq_pow_finrank (K:=F) (V:=LinearMap.range l),
    Module.natCard_eq_pow_finrank (K:=F) (V:=LinearMap.ker l),←pow_add,he]

theorem perp_card [Finite V] {x : V} (hx : x≠0) :
    Nat.card (LinearMap.ker (B.pair x)) = Nat.card V / 2 := by
  have ht : LinearMap.range (B.pair x)=⊤ := by
    obtain ⟨y,hy⟩ := partner B hx
    apply top_unique
    intro a _
    exact ⟨a • y,by rw [map_smul,hy,smul_eq_mul,mul_one]⟩
  have h := card_linear (B.pair x)
  rw [ht,Nat.card_congr (Submodule.topEquiv (R:=F) (M:=F)).toEquiv,Nat.card_zmod] at h
  omega

abbrev NZ (V : Type) [Zero V] := {x : V // x≠0}
def Ortho (x y : NZ V) := y.val≠x.val ∧ B.pair x.val y.val=0
abbrev Pairs := {z : NZ V × NZ V // Ortho B z.1 z.2}

theorem nz_card (V : Type) [Zero V] [Finite V] : Nat.card (NZ V) = Nat.card V-1 := by
  change Nat.card ↥({x : V | x≠0}) = _
  rw [show {x : V | x≠0} = (Set.univ : Set V) \ {0} by ext; simp]
  rw [Nat.card_coe_set_eq,Set.ncard_diff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ]

theorem neighbor_card [Finite V] (x : NZ V) :
    Nat.card {y : NZ V // Ortho B x y} = Nat.card V/2-2 := by
  let W := LinearMap.ker (B.pair x.val)
  have hs : ({x.val,0} : Set V) ⊆ W := by
    simp [Set.insert_subset_iff,W,LinearMap.mem_ker,B.alt]
  let e : {y : NZ V // Ortho B x y} ≃ ↥((W : Set V) \ {x.val,0}) := {
    toFun y := ⟨y.val.val,y.property.2,by simp [y.property.1,y.val.property]⟩
    invFun y := ⟨⟨y.val,fun h => y.property.2 (by simp [h])⟩,
      fun h => y.property.2 (Or.inl h),y.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_coe_set_eq,Set.ncard_diff hs,
    Set.ncard_pair x.property,←Nat.card_coe_set_eq]
  rw [show Nat.card ↥(W : Set V)=Nat.card V/2 from perp_card B x.property]

theorem pairs_card [Finite V] : Nat.card (Pairs B) = (Nat.card V-1)*(Nat.card V/2-2) := by
  rw [←nz_card V]
  exact card_relation _ _ (neighbor_card B)

#print axioms incidence
#print axioms pairs_card

end
end HS.AlmostSimple.BinarySp
