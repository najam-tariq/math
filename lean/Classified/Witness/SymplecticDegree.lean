module

public import Witness.SymplecticMotion

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable [Finite V] {v x y : V} {α : Type} [MulAction (sp B) α] [Finite α]

private theorem same_step (hn : 64 ≤ Nat.card V) (hs : 4*Nat.card α < Nat.card V)
    {a : α} (ha : tr B v • a≠a) (hxy : B.pair x y=0) (hne : x≠y)
    (hx : tr B x • a=tr B v • a) (hy : tr B y • a=tr B v • a) :
    tr B (x+y) • a=tr B v • a := by
  have h0 : x≠0 := fun h => ha (by rw [←hx,h,tr_zero,one_smul])
  have h : tr B (x+y) • a≠a := all_move B hn hs ha (fun e => hne (same_of_sum e))
  have ht := stays B hs h0 hxy a
  rw [shear,mul_smul,mul_smul,hx,←hy,tr_twice] at ht
  exact (ht.resolve_left h).trans hy

omit [Finite α] in
private theorem moving_perp (h : B.pair v x=1)
    (hn : 1<Nat.card (perp B v x)) {a : α} (ha : tr B v • a≠a) :
    ∃ z : perp B v x, shear B v z.val • a≠a := by
  obtain ⟨r,s,hrs⟩ := plane (residual B h) hn
  obtain ⟨z,hz,hm⟩ := one_moves B (x:=r.val) (y:=s.val) hrs (perp_left B r) (perp_left B s) ha
  rcases hz with rfl|rfl|rfl
  · exact ⟨r,hm⟩
  · exact ⟨s,hm⟩
  · exact ⟨r+s,hm⟩

omit [Finite α] in
private theorem two_movers (hn : 64 ≤ Nat.card V) (hv : v≠0)
    {a : α} (ha : tr B v • a≠a) :
    ∃ x y, B.pair v x=0 ∧ B.pair v y=0 ∧ B.pair x y=0 ∧ x≠y ∧ v≠x+y ∧
      shear B v x • a≠a ∧ shear B v y • a≠a := by
  obtain ⟨u,hu⟩ := partner B hv
  have hw : 16≤Nat.card (perp B v u) := by have := perp_size B v u; omega
  obtain ⟨x,hx⟩ := moving_perp B hu (by omega) ha
  let C := residual B hu
  have hx0 : x≠0 := by
    intro e
    apply hx
    rw [e]
    change shear B v 0 • a=a
    rw [shear_trivial,one_smul]
  obtain ⟨t,ht⟩ := partner C hx0
  have hd : 1<Nat.card (perp C x t) := by have := perp_size C x t; omega
  obtain ⟨r,s,hrs⟩ := plane (residual C ht) hd
  obtain ⟨y,hy,hm⟩ := one_moves B (x:=r.val.val) (y:=s.val.val) hrs
    (perp_left B r.val) (perp_left B s.val) ha
  obtain ⟨z,hz⟩ : ∃ z : perp C x t, z.val.val=y := by
    rcases hy with rfl|rfl|rfl
    · exact ⟨r,rfl⟩
    · exact ⟨s,rfl⟩
    · exact ⟨r+s,rfl⟩
  subst y
  refine ⟨x.val,z.val.val,perp_left B x,perp_left B z.val,perp_left C z,?_,?_,hx,hm⟩
  · intro e
    have ht' : B.pair t.val x.val=1 := (sym C t x).trans ht
    rw [e] at ht'
    exact zero_ne_one ((perp_right C z).symm.trans ht')
  · intro e
    have ht' := (sym B u v).trans hu
    rw [e,map_add,perp_right B x,perp_right B z.val,zero_add] at ht'
    exact zero_ne_one ht'

theorem degree_bound [FaithfulSMul (sp B) α] (hn : 64 ≤ Nat.card V) :
    Nat.card V ≤ 4 * Nat.card α := by
  by_contra! hs
  letI : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  obtain ⟨a,ha⟩ : ∃ a : α, tr B v • a≠a := by
    by_contra! h
    apply hv
    apply tr_inj B
    rw [tr_zero]
    exact FaithfulSMul.eq_of_smul_eq_smul (fun x : α => (h x).trans (one_smul _ x).symm)
  obtain ⟨x,y,hx,hy,hxy,hne,hv',hm,hk⟩ := two_movers B hn hv ha
  have tx := moves_together B hs hv hx hm
  have ty := moves_together B hs hv hy hk
  have txy := same_step B hn hs ha hxy hne tx ty
  have ht := same_step B hn hs ha (show B.pair v (x+y)=0 by rw [map_add,hx,hy,zero_add]) hv' rfl txy
  have he := congrArg (fun g : sp B => g • a) (shear_mul B hx hy)
  try dsimp only at he
  rw [if_pos hxy,one_mul,mul_smul,(stays B hs hv hy a).resolve_left hk,
    ←mul_smul,←(shear_comm B hx).eq,mul_smul,(stays B hs hv hx a).resolve_left hm,
    tr_twice] at he
  rw [shear,mul_smul,mul_smul,←txy,tr_twice,ht] at he
  exact ha he.symm

instance finite_sp [Finite V] : Finite (sp B) :=
  Finite.of_injective (fun g : sp B => (g.val : V → V)) (fun _ _ h => sp_ext B (congrFun h))

theorem proper_index [IsSimpleGroup (sp B)] (hn : 64≤Nat.card V)
    (H : Subgroup (sp B)) (hH : H≠⊤) : Nat.card V ≤ 4*H.index := by
  letI : FaithfulSMul (sp B) (sp B ⧸ H) :=
    ⟨fun h => cosetAction_injective_of_simple H hH (Equiv.ext h)⟩
  exact degree_bound B (α:=sp B ⧸ H) hn

#print axioms degree_bound
#print axioms proper_index

end
end HS.AlmostSimple.BinarySp
