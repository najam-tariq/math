module

public import Witness.SymplecticAutomorphisms
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

def perp (x y : V) := LinearMap.ker ((B.pair x).prod (B.pair y))

theorem perp_left {x y : V} (z : perp B x y) : B.pair x z.val=0 :=
  congrArg Prod.fst (show (B.pair x z.val,B.pair y z.val)=(0,0) from z.property)

theorem perp_right {x y : V} (z : perp B x y) : B.pair y z.val=0 :=
  congrArg Prod.snd (show (B.pair x z.val,B.pair y z.val)=(0,0) from z.property)

theorem perp_size [Finite V] (x y : V) : Nat.card V ≤ 4*Nat.card (perp B x y) := by
  have h := card_linear ((B.pair x).prod (B.pair y))
  have hu := Nat.card_le_card_of_injective ((B.pair x).prod (B.pair y)).range.subtype
    Subtype.val_injective
  rw [Nat.card_prod,Nat.card_zmod] at hu
  exact h.trans_le (Nat.mul_le_mul_right _ hu)

def residual {x y : V} (h : B.pair x y=1) : Form (perp B x y) where
  pair := LinearMap.BilinForm.restrict B.pair _
  alt z := B.alt z.val
  nondeg z hz := by
    apply Subtype.ext
    apply B.nondeg
    intro t
    let r := t+B.pair y t • x+B.pair x t • y
    have hr : r∈perp B x y := by
      change (B.pair x r,B.pair y r)=(0,0)
      simp [r,map_add,h,sym B y x,B.alt,twice]
    have he : B.pair z.val r=0 := hz ⟨r,hr⟩
    simpa [r,map_add,sym B z.val x,sym B z.val y,perp_left B z,perp_right B z] using he

theorem plane [Finite V] (hn : 1<Nat.card V) : ∃ x y : V, B.pair x y=1 := by
  letI := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact ⟨x,partner B hx⟩

#print axioms residual
#print axioms perp_size

end
end HS.AlmostSimple.BinarySp
