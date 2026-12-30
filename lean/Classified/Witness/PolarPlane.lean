module

public import Witness.PolarForm
public import Mathlib.LinearAlgebra.Quotient.Card

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

def perp (x y : V) := LinearMap.ker ((B.pair x).prod (B.pair y))

theorem perp_left {x y : V} (z : perp B x y) : B.pair x z.val=0 :=
  congrArg Prod.fst (show (B.pair x z.val,B.pair y z.val)=(0,0) from z.property)

theorem perp_right {x y : V} (z : perp B x y) : B.pair y z.val=0 :=
  congrArg Prod.snd (show (B.pair x z.val,B.pair y z.val)=(0,0) from z.property)


def residual {x y : V} (h : B.pair x y=1) : Form K (perp B x y) where
  pair := LinearMap.BilinForm.restrict B.pair _
  alt z := B.alt z.val
  nondeg z hz := by
    apply Subtype.ext
    apply B.nondeg
    intro t
    let r := t+B.pair y t • x-B.pair x t • y
    have hr : r∈perp B x y := by
      change (B.pair x r,B.pair y r)=(0,0)
      simp [r,map_add,h,skew B y x,B.alt]
    have he : B.pair z.val r=0 := hz ⟨r,hr⟩
    simpa [r,skew B z.val x,skew B z.val y,perp_left B z,perp_right B z] using he

theorem plane [Finite V] (hn : 1<Nat.card V) : ∃ x y : V, B.pair x y=1 := by
  letI := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact ⟨x,partner B hx⟩

theorem card_linear {W : Type} [AddCommGroup W] [Module K W] (l : V →ₗ[K] W) :
    Nat.card V = Nat.card (LinearMap.range l) * Nat.card (LinearMap.ker l) := by
  rw [←Nat.card_congr l.quotKerEquivRange.toEquiv]
  rw [mul_comm]
  exact Submodule.card_eq_card_quotient_mul_card l.ker

theorem perp_exact {x y : V} (h : B.pair x y=1) :
    Nat.card V=Nat.card K*Nat.card K*Nat.card (perp B x y) := by
  let L := (B.pair x).prod (B.pair y)
  have ht : LinearMap.range L = ⊤ := by
    apply top_unique
    rintro ⟨a,b⟩ _
    refine ⟨a • y-b • x,?_⟩
    simp [L,LinearMap.prod_apply,h,skew B y x,B.alt]
  have he := card_linear L
  rw [ht,Nat.card_congr (Submodule.topEquiv (R:=K) (M:=K × K)).toEquiv,Nat.card_prod] at he
  exact he

#print axioms residual
#print axioms perp_exact

end
end HS.AlmostSimple.Polar
