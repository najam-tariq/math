module

public import Witness.SymplecticGeneration

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable [Finite V] {G : Type} [Group G] (f : sp B →* G)

theorem identify (hn : 64≤Nat.card V) {x y : V}
    (hx : x≠0) (hy : y≠0) (hne : y≠x) (he : f (tr B x)=f (tr B y))
    {u v : V} (hu : u≠0) (hv : v≠0) : f (tr B u)=f (tr B v) := by
  have via (g : sp B) : f (tr B (g.val x))=f (tr B (g.val y)) := by
    rw [←conj_tr,←conj_tr,map_mul,map_mul,map_mul,map_mul,he]
  have adj (r s : V) (h : B.pair r s=1) : f (tr B r)=f (tr B s) := by
    rcases bits (B.pair x y) with h0|h1
    · have hl : 1<Nat.card (perp B r s) := by have := perp_size B r s; omega
      letI := Finite.one_lt_card_iff_nontrivial.mp hl
      obtain ⟨t,ht⟩ := exists_ne (0:perp B r s)
      have ht0 : t.val≠0 := fun e => ht (Subtype.ext e)
      have htr : t.val≠r := by
        intro e
        have hh := perp_right B t
        rw [e,sym B s r,h] at hh
        exact one_ne_zero hh
      have hts : t.val≠s := by
        intro e
        have hh := perp_left B t
        rw [e,h] at hh
        exact one_ne_zero hh
      obtain ⟨g,hg,hg'⟩ := move_pair B hx hy hne h0 (first_ne B h) ht0 htr (perp_left B t)
      obtain ⟨k,hk,hk'⟩ := move_pair B hx hy hne h0 (first_ne B ((sym B s r).trans h))
        ht0 hts (perp_right B t)
      exact (show f (tr B r)=f (tr B t.val) by simpa only [hg,hg'] using via g).trans
        (show f (tr B s)=f (tr B t.val) by simpa only [hk,hk'] using via k).symm
    · obtain ⟨g,rfl,rfl⟩ := frame_move B h1 h
      exact via g
  obtain ⟨w,hw,hw',_⟩ := common B hu hv hu hv
  exact (adj _ _ hw).trans (adj _ _ hw').symm

theorem isotropic_three (hn : 64≤Nat.card V) :
    ∃ a b c : V, a≠0 ∧ b≠0 ∧ c≠0 ∧ b+c≠0 ∧ a≠b ∧ a≠c ∧ a≠b+c ∧
      B.pair a b=0 ∧ B.pair a c=0 ∧ B.pair b c=0 := by
  obtain ⟨a,u,ha⟩ := plane B (by omega)
  let C := residual B ha
  have hw : 16 ≤ Nat.card (perp B a u) := by have := perp_size B a u; omega
  obtain ⟨b,t,hb⟩ := plane C (by omega)
  have hd : 1<Nat.card (perp C b t) := by have := perp_size C b t; omega
  letI := Finite.one_lt_card_iff_nontrivial.mp hd
  obtain ⟨c,hc⟩ := exists_ne (0:perp C b t)
  have hbc : b.val ≠ c.val.val := by
    intro he
    have hh := (sym C t b).trans hb
    rw [show b=c.val from Subtype.ext he] at hh
    exact zero_ne_one ((perp_right C c).symm.trans hh)
  have hne (z : perp B a u) : a≠z.val := by
    intro he
    have hh := (sym B u a).trans ha
    rw [he] at hh
    exact zero_ne_one ((perp_right B z).symm.trans hh)
  exact ⟨a,b.val,c.val.val,first_ne B ha,fun e => first_ne C hb (Subtype.ext e),
    fun e => hc (Subtype.ext (Subtype.ext e)),fun e => hbc (same_of_sum e),hne b,hne c.val,
    hne (b+c.val),perp_left B b,perp_left B c.val,perp_left C c⟩

theorem collapse (hn : 64≤Nat.card V) {x y : V}
    (hx : x≠0) (hy : y≠0) (hne : y≠x) (he : f (tr B x)=f (tr B y)) (v : V) :
    f (tr B v)=1 := by
  obtain ⟨a,b,c,ha,hb,hc,hbc,hab,hac,has,h1,h2,h3⟩ := isotropic_three B hn
  have ht (u : V) (hu : u≠0) := identify B f hn hx hy hne he hu ha
  have hk (u : V) (hu : u≠0) (hne : a≠u) :
      f (shear B a u)=f (tr B a) := by
    rw [shear,map_mul,map_mul,ht _ (show a+u≠0 from fun h => hne (same_of_sum h)),
      ht u hu,←map_mul,tr_sq,map_one,one_mul]
  have hh := congrArg f (shear_mul B h1 h2)
  rw [if_pos h3,one_mul,map_mul,hk _ hb hab,hk _ hc hac,hk _ hbc has,←map_mul,tr_sq,map_one] at hh
  by_cases hv : v=0
  · rw [hv,tr_zero,map_one]
  exact (ht v hv).trans hh.symm

#print axioms collapse
#print axioms identify
#print axioms isotropic_three

end
end HS.AlmostSimple.BinarySp
