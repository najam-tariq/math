module

public import Witness.PolarOuter
public import Witness.PolarOddGroups
public import Witness.AlmostSimpleBridge

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [Finite K] [Finite V] {d : ℕ} {G : Type} [Group G] [Finite G]

theorem odd_extension (N : Subgroup G) [N.Normal] (e : N ≃* P B)
    (h2 : (2:K)≠0) (hd : 2≤d) (hV : Nat.card V=Nat.card K^(2*d))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  letI := Fintype.ofFinite K
  obtain ⟨p,hc,j,hp,hq⟩ := FiniteField.card' K
  letI : CharP K p := hc
  letI : Fact p.Prime := ⟨hp⟩
  rw [←Nat.card_eq_fintype_card] at hq
  have hp3 : 3≤p := by
    by_contra! hn
    have he : p=2 := by have := hp.two_le; omega
    have hz := (CharP.cast_eq_zero_iff K p 2).mpr (by rw [he])
    exact h2 (by simpa using hz)
  have h : Setup B p := by
    refine ⟨hp.odd_of_ne_two (by omega),h2,?_,?_⟩
    · rw [hV,hq,←pow_mul]
      exact dvd_pow_self _ (Nat.mul_ne_zero j.ne_zero (by omega))
    · haveI : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [hV]
        exact one_lt_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) (by omega))
      exact exists_ne _
  letI := outer_solvable B h hV
  letI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
    (f:=(outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
  have ho : Nat.card (OuterAut N) ∣ 2*j.val := by
    rw [Nat.card_congr (outerAutCongr e).toEquiv]
    exact outer_dvd B h hV hq
  apply normal_extension_of_solvable_outer N hC (Nat.mul_pos (by decide) j.pos).ne' ho
  exact quotient_mass B hp3 hq j.pos hd hV (e.symm.toMonoidHom.comp (proj B))
    (e.symm.surjective.comp (QuotientGroup.mk'_surjective _))

def coordinateProjective (K : Type) [Field K] (d : ℕ) :
    Projective K d ≃* P (standard K d) := by
  let e := (coordinates K d).symm
  apply QuotientGroup.congr _ _ e
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (Subgroup.centerCongr e ⟨y,hy⟩).property
  · intro h
    exact ⟨e.symm x,(Subgroup.centerCongr e.symm ⟨x,h⟩).property,e.apply_symm_apply _⟩

theorem odd_socle (N : Subgroup G) [N.Normal] (e : N ≃* Projective K d)
    (h2 : (2:K)≠0) (hd : 2≤d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G :=
  odd_extension _ N (e.trans (coordinateProjective K d)) h2 hd (coords_card d) hC

theorem odd_interval {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (e : S ≃* Projective K d) (h2 : (2:K)≠0) (hd : 2≤d) : CosetIndexRepetition H := by
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply FieldGeometry.between_automorphisms H hH (FieldGeometry.conj_faithful hna)
  intro N hN i hC
  exact odd_socle N (i.trans e) h2 hd hC

#print axioms odd_extension
#print axioms odd_socle
#print axioms odd_interval

end
end HS.AlmostSimple.Polar
