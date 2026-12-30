module

public import Witness.SymplecticBlockDegree

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable {v w x y : V} {α : Type} [MulAction (sp B) α]

theorem braid (h : B.pair v w=1) :
    tr B v*tr B w*tr B v=tr B w*tr B v*tr B w := by
  have he (x y : V) (hp : B.pair x y=1) : tr B x*tr B y*tr B x=tr B (y+x) := by
    have hh := conj_tr B (tr B x) y
    rwa [inv_eq_of_mul_eq_one_right (tr_sq B x),tr_apply,hp,one_smul] at hh
  rw [he v w h,he w v ((sym B w v).trans h),add_comm]

theorem one_moves (h : B.pair x y=1) (hx : B.pair v x=0) (hy : B.pair v y=0)
    {a : α} (ha : tr B v • a≠a) :
    ∃ w, (w=x ∨ w=y ∨ w=x+y) ∧ shear B v w • a≠a := by
  by_contra! hn
  have he := congrArg (fun g : sp B => g • a) (shear_mul B hx hy)
  change (shear B v x*shear B v y) • a=_ at he
  try dsimp only at he
  rw [if_neg (by rw [h]; exact one_ne_zero),mul_smul,mul_smul,
    hn y (.inr (.inl rfl)),hn x (.inl rfl),hn (x+y) (.inr (.inr rfl))] at he
  exact ha he.symm

variable [Finite V] [Finite α]

theorem moves_together (hsmall : 4*Nat.card α < Nat.card V)
    (hv : v≠0) (h : B.pair v w=0) {a : α} (ha : shear B v w • a≠a) :
    tr B w • a=tr B v • a := by
  have he := (stays B hsmall hv h a).resolve_left ha
  have hw : w≠0 := fun e => ha (by rw [e,shear_trivial,one_smul])
  rw [shear_sym B h] at ha he
  exact ((stays B hsmall hw
    ((sym B w v).trans h) a).resolve_left ha).symm.trans he

theorem adjacent_moves (hn : 64 ≤ Nat.card V) (hsmall : 4*Nat.card α < Nat.card V)
    (h : B.pair v w=1) {a : α} (ha : tr B v • a≠a) :
    tr B w • a≠a := by
  intro hw
  have hv : v≠0 := by intro he; simp [he] at h
  have hd : 1 < Nat.card (perp B v w) := by have := perp_size B v w; omega
  obtain ⟨r,s,hrs⟩ := plane (residual B h) hd
  obtain ⟨z,hz,hm⟩ := one_moves B (x:=r.val) (y:=s.val) hrs (perp_left B r) (perp_left B s) ha
  have hz' : B.pair v z=0 ∧ B.pair w z=0 := by
    rcases hz with rfl|rfl|rfl
    · exact ⟨perp_left B r,perp_right B r⟩
    · exact ⟨perp_left B s,perp_right B s⟩
    · exact ⟨perp_left B (r+s),perp_right B (r+s)⟩
  have hb : tr B w • (tr B v • a)=tr B v • a := by
    rw [←moves_together B hsmall hv hz'.1 hm,←mul_smul,((tr_comm B _ _).mpr hz'.2).eq,
      mul_smul,hw]
  have he := congrArg (fun g : sp B => g • a) (braid B h)
  try dsimp only at he
  simp only [mul_smul,hw,hb,tr_twice] at he
  exact ha he.symm

theorem all_move (hn : 64 ≤ Nat.card V) (hsmall : 4*Nat.card α < Nat.card V)
    {a : α} (ha : tr B v • a≠a) (hw : w≠0) : tr B w • a≠a := by
  have hv : v≠0 := by intro e; exact ha (by rw [e,tr_zero,one_smul])
  obtain ⟨z,hz,hz',_⟩ := common B hv hw hv hw
  exact adjacent_moves B hn hsmall ((sym B z w).trans hz') (adjacent_moves B hn hsmall hz ha)

#print axioms all_move

end
end HS.AlmostSimple.BinarySp
