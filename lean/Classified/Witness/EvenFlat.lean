module

public import Witness.EvenBlocks

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v u : V} {α : Type} [MulAction (sp B) α] {a : α}

def Flat (a : α) (v u : V) (x : perp B v u) :=
  ∀ t : K, shear B v (t • x.val) • a=tr B v (t^2) • a

theorem flat_or_line (h : B.pair v u=1) (hs : Shifts B a v u) {x y : perp B v u}
    (he : Hit B a v u x y) : Flat B a v u x ∨ ∃ t : K, x=t • y := by
  by_cases hl : ∀ z, (residual B h).pair y z=0 → (residual B h).pair x z=0
  · right
    by_cases hy : y=0
    · have hx := (residual B h).nondeg x (fun z => hl z (by simp [hy]))
      exact ⟨0,by rw [hx,zero_smul]⟩
    exact perp_line (residual B h) hy hl
  push Not at hl
  obtain ⟨z,hy,hx⟩ := hl
  left
  intro t
  let w := (t / (residual B h).pair x z) • z
  have hx' : B.pair x.val w.val=t := by
    change (residual B h).pair x w=t
    rw [show w=_ • z from rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  have hy' : B.pair y.val w.val=0 := by
    change (residual B h).pair y w=0
    rw [show w=_ • z from rfl,map_smul,hy,smul_zero]
  simpa only [hx'] using hit_test B hs he w hy'

theorem flat_unique [Finite K] {c : K} (ha : tr B v c • a≠a)
    {x : perp B v u} {b : K} (hx : Flat B a v u x) (hb : Flat B a v u (b • x)) : b=1 := by
  by_contra hn
  have hz : b^2-1≠0 := sub_ne_zero.mpr
    (fun e => hn (CharTwo.sq_injective (e.trans (one_pow 2).symm)))
  obtain ⟨t,ht⟩ := evsq (K:=K) (c/(b^2-1))
  have he := hb t
  change shear B v (t • b • x.val) • a=_ at he
  rw [←mul_smul,hx (t*b),mul_pow] at he
  have hh : c+t^2=t^2*b^2 := by
    have hm : t^2*(b^2-1)=c := (ht ▸ div_mul_cancel₀ c hz)
    rw [mul_sub,mul_one] at hm
    exact (sub_eq_iff_eq_add.mp hm).symm
  rw [←hh,add_comm,tr_add,mul_smul] at he
  exact ha (MulAction.injective _ he)

#print axioms flat_or_line
#print axioms flat_unique

end
end HS.AlmostSimple.Polar
