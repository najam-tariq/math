module

public import Witness.EvenCollapse

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] [Finite K] [Finite V] {d : ℕ}

theorem ev_simple (hq : 4 ≤ Nat.card K) (hd : 2≤d)
    (hV : Nat.card V=Nat.card K^(2*d)) : IsSimpleGroup (sp B) := by
  have h : 1<Nat.card V := by rw [hV]; exact one_lt_pow₀ (by omega) (by omega)
  letI : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp h
  letI : Nontrivial (sp B) := (ev_inj B).nontrivial
  haveI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨b,hb⟩ := exists_ne (1:Kˣ)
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
  let π := QuotientGroup.mk' H
  have h1 : π g=1 := (QuotientGroup.eq_one_iff g).mpr hg
  have he : π (tr B x 1)=π (tr B (g.val x) 1) := by
    rw [←conj_tr,map_mul,map_mul,map_inv,h1,inv_one,one_mul,mul_one]
  obtain ⟨z,hz,ht⟩ := collapse B π b.val b.ne_zero (fun h => hb (Units.ext h)) hx0 hx he
  apply generate B d hV H
  intro y a
  obtain ⟨s,rfl⟩ := evsq a
  rw [←mul_one (s^2),←tr_scale]
  by_cases hy : s • y=0
  · rw [show tr B (s • y) 1=1 from sp_ext B fun w => by simp [hy,tr_apply]]
    exact H.one_mem
  obtain ⟨r,_,hr⟩ := move_in B ⊤ (fun _ _ => Subgroup.mem_top _) hz hy
  rw [←hr,←conj_tr]
  exact hH.conj_mem _ ((QuotientGroup.eq_one_iff _).mp ht) _

#print axioms ev_simple

end
end HS.AlmostSimple.Polar
