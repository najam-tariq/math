module

public import Witness.UnitRange

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]

theorem unitary_socle {G : Type} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [IsSimpleGroup N] (h : FieldSize K q) (e : N ≃* PSU K n) (hn : 3≤n)
    (hm : 100 ≤ bits q n) (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) :
    CosetIndexRepetition G := by
  obtain ⟨l,f,hl,hc,hf,he⟩ := size_field h
  letI : CharP K l := hc
  letI : Fact l.Prime := ⟨hl⟩
  letI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
  letI := outer_solvable h hn
  letI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
    (f:=(outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
  letI := quotient_solvable_of_outer N hC
  have ht : Nat.card (G ⧸ N) ≤ (bits q n)^2 := by
    have hd := quotient_card_dvd_outer N hC
    rw [Nat.card_congr (outerAutCongr e).toEquiv] at hd
    have hg := Nat.gcd_pos_of_pos_left n (Nat.succ_pos q)
    exact (Nat.le_of_dvd (by positivity) (hd.trans (outer_dvd h hn he))).trans
      (bound_outer hl he hn hm)
  by_cases hn' : 6≤n
  · simp only [bits,expBound,if_pos hn'] at hm ht
    exact rows_extension N h e hn' hm ht
  simp only [bits,expBound,if_neg hn',pow_one] at hm ht
  exact large_extension N h e hn hm (by nlinarith) ht

theorem unitary_interval {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (h : FieldSize K q) (e : S ≃* PSU K n) (hn : 3≤n) (hm : 100 ≤ bits q n) :
    CosetIndexRepetition H := by
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply FieldGeometry.between_automorphisms H hH (FieldGeometry.conj_faithful hna)
  intro N hN i hC
  letI : IsSimpleGroup N := i.isSimpleGroup
  exact unitary_socle N h (i.trans e) hn hm hC

omit [StarRing K] in
theorem high_interval {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (hk : Nat.card K=q^2) (hn : 102≤n)
    (e : letI := quadraticStar hk; S ≃* PSU K n) : CosetIndexRepetition H := by
  letI := quadraticStar hk
  have hq : 2≤q := by
    have he : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    rw [hk] at he
    by_contra! hl
    interval_cases q <;> norm_num at he
  exact unitary_interval hna H hH (K:=K) ⟨hq,hk,fun _ => rfl⟩ e (by omega) (high_bits hq hn)

#print axioms high_interval
#print axioms unitary_socle
#print axioms unitary_interval

end
end HS.AlmostSimple.Hermitian
