module

public import Witness.SymplecticDisplacement

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

def Inside (g : sp B) (z : Pairs B) : Prop :=
  z.val.1.val∈space B g ∧ z.val.2.val∈space B g

private theorem distinct_pairs (W : Type) [Zero W] [Finite W] :
    Nat.card {z : NZ W × NZ W // z.2≠z.1} = (Nat.card W-1)*(Nat.card W-2) := by
  have he (x : NZ W) : Nat.card {y : NZ W // y≠x}=Nat.card W-2 := by
    change Nat.card ↥({y : NZ W | y≠x})=_
    rw [show {y : NZ W | y≠x}=(Set.univ : Set (NZ W)) \ {x} by ext; simp,
      Nat.card_coe_set_eq,Set.ncard_diff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,nz_card]
    omega
  exact (card_relation (fun x y : NZ W => y≠x) _ he).trans (by rw [nz_card])

theorem inside_card [Finite V] (g : sp B) (hg : g*g=1) :
    Nat.card {z : Pairs B // Inside B g z} =
      (Nat.card (space B g)-1)*(Nat.card (space B g)-2) := by
  let W := space B g
  let e : {z : NZ W × NZ W // z.2≠z.1} ≃ {z : Pairs B // Inside B g z} := {
    toFun z := ⟨⟨(⟨z.val.1.val.val,fun he => z.val.1.property (Subtype.ext he)⟩,
      ⟨z.val.2.val.val,fun he => z.val.2.property (Subtype.ext he)⟩),
      fun he => z.property (Subtype.ext (Subtype.ext he)),
      isotropic B g hg z.val.1.val.property z.val.2.val.property⟩,
      z.val.1.val.property,z.val.2.val.property⟩
    invFun z := ⟨(⟨⟨z.val.val.1.val,z.property.1⟩,
      fun he => z.val.val.1.property (congrArg Subtype.val he)⟩,
      ⟨⟨z.val.val.2.val,z.property.2⟩,
      fun he => z.val.val.2.property (congrArg Subtype.val he)⟩),
      fun he => z.val.property.1 (congrArg (fun x : NZ W => x.val.val) he)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr e).symm.trans (distinct_pairs W)

def nzPerm (g : sp B) : Equiv.Perm (NZ V) :=
  g.val.toEquiv.subtypeEquiv (fun _ => g.val.map_ne_zero_iff.symm)

variable (f : MulAut (sp B))

theorem intertwine (g : sp B) (x : NZ V) :
    f g * f (tr B x.val) * (f g)⁻¹=f (tr B (nzPerm B g x).val) := by
  rw [←map_inv,←map_mul,←map_mul,conj_tr]
  rfl

theorem space_card (x y : NZ V) :
    Nat.card (space B (f (tr B x.val)))=Nat.card (space B (f (tr B y.val))) := by
  obtain ⟨g,hg⟩ := move B x.property y.property
  have he := intertwine B f g x
  rw [show nzPerm B g x=y from Subtype.ext hg] at he
  exact Nat.card_congr ((f g).val.toEquiv.subtypeEquiv (space_transport B _ _ _ he))

theorem through_pair (z w : Pairs B) :
    Nat.card {x : NZ V // Inside B (f (tr B x.val)) z} =
    Nat.card {x : NZ V // Inside B (f (tr B x.val)) w} := by
  obtain ⟨g,hg,hg'⟩ := move_pair B z.val.1.property z.val.2.property z.property.1 z.property.2
    w.val.1.property w.val.2.property w.property.1 w.property.2
  apply Nat.card_congr
  refine (nzPerm B (f.symm g)).subtypeEquiv ?_
  intro x
  have he := intertwine B f (f.symm g) x
  rw [f.apply_symm_apply] at he
  change Inside B _ z ↔ Inside B _ w
  unfold Inside
  rw [←hg,←hg',←space_transport B _ _ _ he,←space_transport B _ _ _ he]

theorem pair_divisibility [Finite V] (v : NZ V) :
    Nat.card V/2-2 ∣
      (Nat.card (space B (f (tr B v.val)))-1)*(Nat.card (space B (f (tr B v.val)))-2) := by
  let k := Nat.card (space B (f (tr B v.val)))
  have ha (x : NZ V) : Nat.card {z : Pairs B // Inside B (f (tr B x.val)) z} = (k-1)*(k-2) := by
    rw [inside_card B _ (by rw [←map_mul,tr_sq,map_one]),space_card B f x v]
  have h := incidence (fun x : NZ V => Inside B (f (tr B x.val))) _ ha (through_pair B f)
  rw [pairs_card,nz_card] at h
  have hn : 0 < Nat.card V-1 := (nz_card V) ▸ (by
    letI : Nonempty (NZ V) := ⟨v⟩
    exact Nat.card_pos (α:=NZ V))
  exact Nat.dvd_of_mul_dvd_mul_left hn h

#print axioms pair_divisibility

end
end HS.AlmostSimple.BinarySp
