module

public import Witness.SymplecticIncidence

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

def shift (g : sp B) : V →ₗ[F] V := g.val.toLinearMap + LinearMap.id
abbrev space (g : sp B) := LinearMap.range (shift B g)

theorem shift_apply (g : sp B) (v : V) : shift B g v=g.val v+v := rfl

theorem flip (g : sp B) (hg : g*g=1) (x y : V) :
    B.pair (g.val x) y=B.pair x (g.val y) := by
  have hh := g.property x (g.val y)
  rw [←act_mul,hg,act_one] at hh
  exact hh

theorem isotropic (g : sp B) (hg : g*g=1) {x y : V}
    (hx : x∈space B g) (hy : y∈space B g) : B.pair x y=0 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  simp only [shift_apply,map_add,LinearMap.add_apply,g.property x y,flip B g hg x y]
  rw [add_comm (B.pair x (g.val y)) (B.pair x y),twice]

theorem space_le [Finite V] (g : sp B) (hg : g*g=1) :
    Nat.card (space B g)*Nat.card (space B g) ≤ Nat.card V := by
  have hk : space B g ≤ LinearMap.ker (shift B g) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,shift_apply,shift_apply,map_add,←act_mul,hg,act_one,add_comm x,twice]
  have hc := Nat.card_le_card_of_injective (Submodule.inclusion hk) (Submodule.inclusion_injective hk)
  exact (Nat.mul_le_mul_left _ hc).trans_eq (card_linear (shift B g)).symm

theorem space_transport (g h k : sp B) (he : g*h*g⁻¹=k) (v : V) :
    v∈space B h ↔ g.val v∈space B k := by
  have hw (x : V) : g.val (shift B h x)=shift B k (g.val x) := by
    rw [shift_apply,shift_apply,map_add,←he,act_mul,act_mul,act_inv]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(hw x).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := g.val.surjective y
    exact ⟨x,g.val.injective ((hw x).trans hy)⟩

#print axioms space_le

end
end HS.AlmostSimple.BinarySp
