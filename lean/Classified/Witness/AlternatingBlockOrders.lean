module

public import Witness.AlternatingSimpleAll
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm MulAction
open scoped Pointwise

noncomputable section

variable {I F : Type*}

/-- The actual subgroup that permutes the rows of a product. -/
def productBlockStabilizer (I F : Type*) : Subgroup (Perm (I × F)) where
  carrier := {g | ∃ q : Perm I, ∀ x, (g x).1 = q x.1}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p*q, fun x => ?_⟩
    change (g (h x)).1 = p (q x.1)
    rw [hp,hq]
  inv_mem' := by
    rintro g ⟨q,hq⟩
    refine ⟨q⁻¹, fun x => ?_⟩
    apply q.injective
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Perm.inv_def] using
      (hq (g.symm x)).symm

private def fromBlockData (q : Perm I) (r : I → Perm F) : Perm (I × F) where
  toFun x := (q x.1, r x.1 x.2)
  invFun x := (q.symm x.1, (r (q.symm x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

private def blockSlice (g : Perm (I × F)) (q : Perm I)
    (h : ∀ x, (g x).1 = q x.1) (i : I) : Perm F where
  toFun x := (g (i,x)).2
  invFun y := (g.symm (q i,y)).2
  left_inv x := by
    have he : (q i, (g (i,x)).2) = g (i,x) := Prod.ext (h (i,x)).symm rfl
    change (g.symm (q i, (g (i,x)).2)).2 = x
    rw [he]
    simp
  right_inv y := by
    have he : (g.symm (q i,y)).1 = i := by
      apply q.injective
      simpa using (h (g.symm (q i,y))).symm
    have he' : (i, (g.symm (q i,y)).2) = g.symm (q i,y) := Prod.ext he.symm rfl
    change (g (i, (g.symm (q i,y)).2)).2 = y
    rw [he']
    simp

private def productBlockStabilizerEquiv [Nonempty F] :
    (Perm I × (I → Perm F)) ≃ productBlockStabilizer I F := by
  classical
  let f : (Perm I × (I → Perm F)) → productBlockStabilizer I F :=
    fun ⟨q,r⟩ => ⟨fromBlockData q r, ⟨q,fun _ => rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · obtain ⟨x⟩ := ‹Nonempty F›
    rintro ⟨p,r⟩ ⟨q,s⟩ he
    have he' : fromBlockData p r = fromBlockData q s := congrArg Subtype.val he
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact congrArg (fun v : Perm (I × F) => (v (i,x)).1) he'
    · funext i
      apply Equiv.ext
      intro y
      exact congrArg (fun v : Perm (I × F) => (v (i,y)).2) he'
  · rintro ⟨g,hg⟩
    obtain ⟨q,hq⟩ := hg
    refine ⟨⟨q,blockSlice g q hq⟩,?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact Prod.ext (hq x).symm rfl

theorem productBlockStabilizer_card [Finite I] [Finite F] [Nonempty F] :
    Nat.card (productBlockStabilizer I F) =
      (Nat.card F).factorial ^ Nat.card I * (Nat.card I).factorial := by
  rw [← Nat.card_congr (productBlockStabilizerEquiv (I := I) (F := F)),
    Nat.card_prod, Nat.card_fun, Nat.card_perm, Nat.card_perm, mul_comm]

/-- Parity cuts the order in half. A swap within any single row
preserves the block system and has odd sign. -/
theorem productBlockStabilizer_even_card [Finite I] [Finite F] [Nonempty I] [Nontrivial F]
    [DecidableEq I] [DecidableEq F] [Fintype I] [Fintype F] :
    Nat.card ((alternatingGroup (I × F)).subgroupOf (productBlockStabilizer I F)) =
      (Nat.card F).factorial ^ Nat.card I * (Nat.card I).factorial / 2 := by
  let C := productBlockStabilizer I F
  let ρ : C →* ℤˣ := sign.comp C.subtype
  have hρ : Function.Surjective ρ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨a,b,hab⟩ := exists_pair_ne F
    have hs : swap (i,a) (i,b) ∈ C := by
      refine ⟨1,?_⟩
      intro x
      by_cases h₁ : x = (i,a)
      · subst x; simp
      by_cases h₂ : x = (i,b)
      · subst x; simp
      exact congrArg Prod.fst (swap_apply_of_ne_of_ne h₁ h₂)
    intro u
    rcases Int.units_eq_one_or u with h | h
    · exact ⟨1,(map_one ρ).trans h.symm⟩
    · refine ⟨⟨swap (i,a) (i,b),hs⟩,?_⟩
      change sign (swap (i,a) (i,b)) = u
      rw [h,sign_swap (fun h => hab (congrArg Prod.snd h))]
  have hk : ρ.ker = (alternatingGroup (I × F)).subgroupOf C := rfl
  have hi : ρ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hρ, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have he := ρ.ker.card_mul_index
  rw [hi, productBlockStabilizer_card] at he
  rw [← hk, ← he, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private def blockTranslateEquiv {G X : Type*} [Group G] [MulAction G X]
    (g : G) (B : Set X) : B ≃ (g • B : Set X) where
  toFun x := ⟨g • x.1, Set.smul_mem_smul_set_iff.mpr x.2⟩
  invFun y := ⟨g⁻¹ • y.1, (Set.smul_mem_smul_set_iff (a := g)).mp (by
    simpa only [smul_inv_smul] using y.2)⟩
  left_inv x := Subtype.ext (inv_smul_smul _ _)
  right_inv y := Subtype.ext (smul_inv_smul _ _)

/-- Every transitive imprimitive subgroup of the actual alternating group
has order dividing the even block stabilizer for some proper factorization
of the degree. The even stabilizer is counted directly above. -/
theorem alternating_imprimitive_order_dvd {X : Type*} [Fintype X] [DecidableEq X]
    (H : Subgroup (alternatingGroup X)) [IsPretransitive H X]
    (himp : ¬ IsPreprimitive H X) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a*b = Nat.card X ∧
      Nat.card H ∣ a.factorial ^ b * b.factorial / 2 := by
  classical
  have hex : ∃ B : Set X, IsBlock H B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
    by_contra! hh
    exact himp ⟨fun h => or_iff_not_imp_left.mpr (fun hn => hh _ h (Set.not_subsingleton_iff.mp hn))⟩
  obtain ⟨B,hB,hns,hne⟩ := hex
  have hnB : B.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => hns (he.symm ▸ Set.subsingleton_empty))
  let C := orbit H B
  have hp : Setoid.IsPartition C := (hB.isBlockSystem hnB).1
  let π (x : X) : C := ⟨(hp.2 x).choose,(hp.2 x).choose_spec.1.1⟩
  have hmem (x : X) : x ∈ (π x).val := (hp.2 x).choose_spec.1.2
  have huniq (x : X) (c : C) (h : x ∈ c.val) : π x = c :=
    Subtype.ext ((hp.2 x).choose_spec.2 c.val ⟨c.2,h⟩).symm
  have hπ (g : H) (x : X) : π (g • x) = g • π x :=
    huniq _ _ (Set.smul_mem_smul_set_iff.mpr (hmem x))
  let slice (c : C) : {x // π x = c} ≃ B :=
    (Equiv.subtypeEquivRight (fun x => ⟨fun h => h ▸ hmem x, huniq x c⟩)).trans (by
      have ht := mem_orbit_iff.mp c.2
      exact ht.choose_spec ▸ (blockTranslateEquiv ht.choose B).symm)
  let e : X ≃ C × B := (Equiv.sigmaFiberEquiv π).symm.trans (Equiv.sigmaEquivProdOfEquiv slice)
  have he (x : X) : (e x).1 = π x := rfl
  have hb : 1 < Nat.card B := by
    apply Finite.one_lt_card_iff_nontrivial.mpr
    obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hns
    exact ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hxy (congrArg Subtype.val h)⟩⟩
  have hc : 1 < Nat.card C := by
    have hlt := Set.ncard_lt_card hne
    have hmul := hB.ncard_block_mul_ncard_orbit_eq hnB
    change Nat.card B < Nat.card X at hlt
    change Nat.card B * Nat.card C = Nat.card X at hmul
    by_contra! h
    have he' := Nat.mul_le_mul_left (Nat.card B) h
    omega
  letI : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp hb
  letI : Nonempty C := ⟨⟨B,mem_orbit_self B⟩⟩
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype C := Fintype.ofFinite _
  let K := productBlockStabilizer C B
  let L := (alternatingGroup (C × B)).subgroupOf K
  let φ : H →* Perm (C × B) :=
    e.permCongrHom.toMonoidHom.comp ((alternatingGroup X).subtype.comp H.subtype)
  have hφ : Function.Injective φ :=
    e.permCongrHom.injective.comp (Subtype.coe_injective.comp Subtype.coe_injective)
  let ψ : H →* K := φ.codRestrict K (fun g => by
    refine ⟨MulAction.toPerm g,?_⟩
    intro x
    change (e (g • e.symm x)).1 = g • x.1
    rw [he,hπ,← he,e.apply_symm_apply])
  let η : H →* L := ψ.codRestrict L (fun g => by
    change e.permCongr (((g : alternatingGroup X) : Perm X)) ∈ alternatingGroup (C × B)
    rw [mem_alternatingGroup,sign_permCongr]
    exact mem_alternatingGroup.mp g.1.2)
  have hη : Function.Injective η := fun g h eq => hφ
    (congrArg (fun z : L => ((z : K) : Perm (C × B))) eq)
  refine ⟨Nat.card B,Nat.card C,hb,hc,?_,?_⟩
  · rw [Nat.card_congr e, Nat.card_prod, mul_comm]
  · have hd := Subgroup.card_dvd_of_injective η hη
    change Nat.card H ∣ Nat.card ((alternatingGroup (C × B)).subgroupOf (productBlockStabilizer C B)) at hd
    rwa [productBlockStabilizer_even_card] at hd

#print axioms productBlockStabilizer_card
#print axioms productBlockStabilizer_even_card
#print axioms alternating_imprimitive_order_dvd

end
end HS.AlmostSimple
