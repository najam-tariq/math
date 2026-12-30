module

public import Witness.EvenOuter
public import Witness.EvenDegree
public import Witness.EvenMass
public import Witness.PolarOddSocle

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [Finite K] [Finite V] [CharP K 2] {d : ℕ} {G : Type} [Group G] [Finite G]

theorem even_extension (N : Subgroup G) [N.Normal] (e : N ≃* sp B)
    (hfield : 4≤Nat.card K) (hd : 2≤d) (hV : Nat.card V=Nat.card K^(2*d))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  letI := Fintype.ofFinite K
  obtain ⟨j,_,hq⟩ := FiniteField.card K 2
  rw [←Nat.card_eq_fintype_card] at hq
  have hdiv : 2 ∣ Nat.card V := by
    rw [hV,hq,←pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero j.ne_zero (by omega))
  letI : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hV]; exact one_lt_pow₀ (by omega) (by omega))
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  obtain ⟨u,hu⟩ := partner B hv
  letI := even_solvable B hu hdiv
  letI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
    (f:=(outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
  have ho : Nat.card (OuterAut N) ∣ 2*j.val := by
    rw [Nat.card_congr (outerAutCongr e).toEquiv]
    exact even_outer_dvd B hu hdiv hq
  apply normal_extension_of_solvable_outer N hC (Nat.mul_pos (by decide) j.pos).ne' ho
  letI := ev_simple B hfield hd hV
  letI : IsSimpleGroup N := e.isSimpleGroup
  apply even_mass ((Nat.card_congr e.toEquiv).trans (card_sp B d hV)) _ hd hq hfield
  intro H hH
  rw [←H.index_map_equiv e]
  apply ev_index B hfield hd hV
  intro he
  apply hH
  exact Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he))

theorem even_socle (N : Subgroup G) [N.Normal] (e : N ≃* Projective K d)
    (hfield : 4≤Nat.card K) (hd : 2≤d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  let i := (QuotientGroup.quotientMulEquivOfEq (ev_center (standard K d))).trans
    QuotientGroup.quotientBot
  exact even_extension _ N ((e.trans (coordinateProjective K d)).trans i) hfield hd (coords_card d) hC

#print axioms even_extension
#print axioms even_socle

end
end HS.AlmostSimple.Polar
