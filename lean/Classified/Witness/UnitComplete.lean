module

public import Witness.UnitLowMass

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n q : ℕ} [Finite K]

theorem all_unitary_socles {G : Type} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [IsSimpleGroup N] (h : FieldSize K q) (e : N ≃* PSU K n) (hn : 3≤n)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  by_cases hd : 6≤n
  · exact socle_six N h e hd hC
  rcases le_or_gt 100 (bits q n) with hm|hm
  · exact unitary_socle N h e (by omega) hm hC
  obtain ⟨p,f,hp,hc,hf,he⟩ := size_field h
  letI : CharP K p := hc
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
  letI := outer_solvable h (by omega : 3≤n)
  letI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
    (f:=(outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
  have hd : Nat.card (OuterAut N) ∣ weight n q f := by
    rw [Nat.card_congr (outerAutCongr e).toEquiv]
    exact outer_dvd h (by omega) he
  have hg := Nat.gcd_pos_of_pos_left n (Nat.succ_pos q)
  exact normal_extension_of_solvable_outer N hC (by unfold weight; positivity) hd
    (low_mass h hn (by omega) e hp he hf hm)

omit [StarRing K] in
theorem all_unitary_intervals {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (hk : Nat.card K=q^2) (hn : 3≤n)
    (e : letI := quadraticStar hk; S ≃* PSU K n) : CosetIndexRepetition H := by
  letI := quadraticStar hk
  have hq : 2≤q := by
    have he : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    rw [hk] at he
    by_contra! hl
    interval_cases q <;> norm_num at he
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply FieldGeometry.between_automorphisms H hH (FieldGeometry.conj_faithful hna)
  intro N hN i hC
  letI : IsSimpleGroup N := i.isSimpleGroup
  exact all_unitary_socles N (K:=K) ⟨hq,hk,fun _ => rfl⟩ (i.trans e) hn hC

#print axioms all_unitary_socles
#print axioms all_unitary_intervals

end
end HS.AlmostSimple.Hermitian
