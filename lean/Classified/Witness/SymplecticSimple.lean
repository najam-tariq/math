module

public import Witness.SymplecticCollapse

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable [Finite V] {d : ℕ}

omit [AddCommGroup V] [Module F V] [Finite V] in
theorem size_ge (hd : 3≤d) (hv : Nat.card V=2^(2*d)) : 64≤Nat.card V := by
  rw [hv]
  exact Nat.pow_le_pow_right (by decide : 0<2) (show 6≤2*d by omega)

theorem simple (hd : 3≤d) (hv : Nat.card V=2^(2*d)) : IsSimpleGroup (sp B) := by
  have hn := size_ge hd hv
  letI : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nontrivial (sp B) := (tr_inj B).nontrivial
  constructor
  intro H hH
  by_cases h : H=⊥
  · exact Or.inl h
  right
  obtain ⟨g,hg,hne⟩ : ∃ g∈H, g≠1 := by
    by_contra! hz
    exact h (bot_unique fun z hz' => Subgroup.mem_bot.mpr (hz z hz'))
  obtain ⟨x,hx⟩ : ∃ x, g.val x≠x := by
    by_contra! he
    exact hne (sp_ext B he)
  have hx0 : x≠0 := fun he => hx (by rw [he,map_zero])
  let f := QuotientGroup.mk' H
  have h1 : f g=1 := (QuotientGroup.eq_one_iff g).mpr hg
  have he : f (tr B x)=f (tr B (g.val x)) := by
    rw [←conj_tr,map_mul,map_mul,map_inv,h1,inv_one,one_mul,mul_one]
  apply generate B d hv H
  intro v
  exact (QuotientGroup.eq_one_iff _).mp
    (collapse B f hn hx0 (g.val.map_ne_zero_iff.mpr hx0) hx he v)

omit [Finite V] in
theorem center_eq_bot : Subgroup.center (sp B)=⊥ := by
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply sp_ext B
  intro x
  apply tr_inj B
  rw [←conj_tr,←Subgroup.mem_center_iff.mp hg (tr B x),mul_inv_cancel_right,act_one]

theorem outer_one (hd : 3≤d) (hv : Nat.card V=2^(2*d)) :
    Nat.card (OuterAut (sp B))=1 := by
  have h : innerAut (sp B)=⊤ := top_unique fun g _ => all_inner B (size_ge hd hv) g
  exact Subgroup.index_eq_one.mpr h

#print axioms simple
#print axioms center_eq_bot
#print axioms outer_one

end
end HS.AlmostSimple.BinarySp
