module

public import Witness.EvenSimple
public import Witness.SimpleCosetIndex

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section


open MulAction

theorem sylow_fixed_dvd {G α : Type} [Group G] [Finite G] [MulAction G α]
    [MulAction.IsPretransitive G α] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : α) (hx : x ∈ fixedPoints P α) :
    Nat.card (fixedPoints P α) ∣ Nat.card G := by
  let U := Subgroup.normalizer (P.toSubgroup : Set G)
  have hf : fixedPoints P α=orbit U x := by
    ext y
    constructor
    · intro hy
      obtain ⟨g,hg⟩ := exists_smul_eq G x y
      let T := MulAction.stabilizer G y
      have hP : P.toSubgroup ≤ T := fun a ha => hy ⟨a,ha⟩
      have hQ : (g • P).toSubgroup ≤ T := by
        rintro _ ⟨a,ha,rfl⟩
        have hh : a • x=x := hx ⟨a,ha⟩
        change (g*a*g⁻¹) • y=y
        rw [←hg,mul_smul,inv_smul_smul,mul_smul,hh]
      obtain ⟨t,ht⟩ := exists_smul_eq T ((g • P).subtype hQ) (P.subtype hP)
      rw [Sylow.smul_subtype] at ht
      have he : (t.val*g) • P=P := by
        rw [mul_smul]
        exact Sylow.subtype_injective ht
      exact ⟨⟨t.val*g,Sylow.smul_eq_iff_mem_normalizer.mp he⟩,
        by change (t.val*g) • x=y; rw [mul_smul,hg]; exact t.property⟩
    · rintro ⟨g,rfl⟩ ⟨a,ha⟩
      have he : g.val⁻¹ • P=P := Sylow.smul_eq_iff_mem_normalizer.mpr (U.inv_mem g.property)
      have ht : g.val⁻¹*a*g.val ∈ P := by
        rw [←he]
        exact ⟨a,ha,by simp⟩
      have hh : (g.val⁻¹*a*g.val) • x=x := hx ⟨_,ht⟩
      change a • (g.val • x)=g.val • x
      apply MulAction.injective g.val⁻¹
      simpa [mul_smul] using hh
  rw [hf,Nat.card_congr (orbitEquivQuotientStabilizer U x)]
  exact (MulAction.stabilizer U x).card_quotient_dvd_card.trans U.card_subgroup_dvd_card

theorem fixed_obstruction {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ}
    [Fact p.Prime] (hp : p ∣ Nat.card G) (H : Subgroup G) (hH : H≠⊤) (hi : ¬p ∣ H.index) :
    ∃ k, k<H.index ∧ k ∣ Nat.card G ∧ H.index % p=k%p := by
  let P : Sylow p G := Sylow.nonempty.some
  let A := G ⧸ H
  have hP : Nontrivial P := by
    by_contra! h
    have hcard := P.toSubgroup.index_mul_card
    rw [Nat.card_unique,mul_one] at hcard
    exact P.not_dvd_index (hcard.symm ▸ hp)
  have hF := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card A hi
  obtain ⟨x,hx⟩ := hF
  refine ⟨Nat.card (fixedPoints P A),?_,sylow_fixed_dvd P x hx,P.isPGroup'.card_modEq_card_fixedPoints A⟩
  obtain ⟨g,hg⟩ := exists_ne (1:P)
  have ne : ∃ a : A, a ∉ fixedPoints P A := by
    by_contra! h
    apply hg
    apply Subtype.ext
    change g.val=(1:G)
    apply cosetAction_injective_of_simple H hH
    apply Equiv.ext
    intro y
    exact (show g.val • y=y from h y g).trans (one_smul G y).symm
  obtain ⟨y,hy⟩ := ne
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite (fixedPoints P A)
  change Nat.card (fixedPoints P A) < Nat.card A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p:=fun a => a∈fixedPoints P A) hy

theorem not_twentyfour {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hs : Nat.card G=979200) (H : Subgroup G) (hH : H≠⊤) : H.index≠24 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro he
  obtain ⟨k,hk,hdiv,hmod⟩ := fixed_obstruction (p:=17)
    (by rw [hs]; decide) H hH (by rw [he]; decide)
  rw [he] at hk hmod
  rw [show k=7 by omega,hs] at hdiv
  absurd hdiv
  decide

theorem not_thirty {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hs : Nat.card G=979200) (H : Subgroup G) (hH : H≠⊤) : H.index≠30 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro he
  obtain ⟨k,hk,hdiv,hmod⟩ := fixed_obstruction (p:=17)
    (by rw [hs]; decide) H hH (by rw [he]; decide)
  rw [he] at hk hmod
  rw [show k=13 by omega,hs] at hdiv
  absurd hdiv
  decide

#print axioms not_thirty
#print axioms sylow_fixed_dvd
#print axioms not_twentyfour

end
end HS.AlmostSimple.Polar
