module

public import Witness.UnitNull

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]
theorem char_dvd (h : FieldSize K q) : ∃ l : ℕ, l.Prime ∧ CharP K l ∧ l ∣ q := by
  letI := Fintype.ofFinite K
  obtain ⟨l,hc,f,hl,hf⟩ := FiniteField.card' K
  rw [←Nat.card_eq_fintype_card,h.card] at hf
  exact ⟨l,hl,hc,hl.dvd_of_dvd_pow (hf.symm ▸ dvd_pow_self l f.ne_zero)⟩

theorem root_preimage [Fact p.Prime] [CharP K p] (h : FieldSize K q)
    (hn : 3≤n) (hd : p ∣ q) (hv : lengthSq v=0) (hne : v≠0)
    (F : MulAut (PSU K n)) :
    ∃ x : Vec K n, ∃ hx : lengthSq x=0, x≠0 ∧
      ∀ a, ∃ b, F (root hx a)=root hv b := by
  let φ := F.toMonoidHom.comp (π K n)
  have hφ : Function.Surjective φ := F.surjective.comp (QuotientGroup.mk'_surjective _)
  obtain ⟨S,hS⟩ := ((flag_group p hn v).map (π K n)).exists_le_sylow
  obtain ⟨T,hT⟩ := Sylow.mapSurjective_surjective hφ p S
  obtain ⟨x,hx,hx0,hfix⟩ := fixed_null h hn hd T
  refine ⟨x,hx,hx0,fun a => root_central h hn hd hv hne _ ?_⟩
  intro g hg
  have hm : π K n g∈T.toSubgroup.map φ := by
    rw [←Sylow.coe_mapSurjective hφ,hT]
    exact hS ⟨g,hg,rfl⟩
  obtain ⟨t,ht,he⟩ := hm
  rw [←he]
  have hh : Commute t (transvection hx a.toAdd) := by
    rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
    exact tr_scale hx t 1 (by rw [one_smul,hfix t ht]) _ _ (by simp [norm])
  exact hh.symm.map φ

theorem root_image (h : FieldSize K q) (hn : 3≤n) (hv : lengthSq v=0) (hne : v≠0)
    (F : MulAut (PSU K n)) :
    ∃ x : Vec K n, ∃ hx : lengthSq x=0, x≠0 ∧
      ∃ σ : MulAut (Parameter K), ∀ a, F (root hv a)=root hx (σ a) := by
  obtain ⟨l,hl,hc,hd⟩ := char_dvd h
  letI : CharP K l := hc
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨x,hx,hx0,ht⟩ := root_preimage h hn hd hv hne F.symm
  choose s hs using ht
  have hi : Function.Injective s := by
    intro a b hab
    apply root_inj h hn hx hx0
    apply F.symm.injective
    rw [hs,hs,hab]
  let τ : MulAut (Parameter K) := {
    Equiv.ofBijective s ((Nat.bijective_iff_injective_and_card s).mpr ⟨hi,rfl⟩) with
    map_mul' := by
      intro a b
      change s (a*b)=s a*s b
      apply root_inj h hn hv hne
      rw [map_mul,←hs,←hs,←hs,map_mul,map_mul] }
  refine ⟨x,hx,hx0,τ.symm,fun a => F.symm.injective ?_⟩
  rw [F.symm_apply_apply,hs]
  exact congrArg (root hv) (τ.apply_symm_apply a).symm

#print axioms root_image

end
end HS.AlmostSimple.Hermitian
