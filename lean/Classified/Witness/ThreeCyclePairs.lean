module

public import Witness.AlternatingSixPerms
public import Mathlib.GroupTheory.Perm.Finite

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm

private def threeCyclesSix : Finset (Perm (Fin 6)) :=
  (smallPerms 6).filter fun p => p.support.card = 3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem threeCyclesSix_pair_check :
    ∀ f g : threeCyclesSix,
      ((f : Perm (Fin 6)) * (g : Perm (Fin 6)))^2 = 1 →
      (f : Perm (Fin 6)) * (g : Perm (Fin 6)) ≠ 1 →
      ((f : Perm (Fin 6)).support ∩ (g : Perm (Fin 6)).support).card = 2 ∧
        ∃ a : Fin 6, (f : Perm (Fin 6)) a = (g : Perm (Fin 6)) a ∧ (f : Perm (Fin 6)) a ≠ a := by
  decide +kernel

private theorem relabel_support {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (f : Perm α) :
    (e.permCongrHom f).support = f.support.map e.toEmbedding := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_support]
  change e (f (e.symm (e x))) ≠ e x ↔ _
  rw [e.symm_apply_apply, e.injective.ne_iff]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff,
    exists_eq_right, mem_support]

/-- When two three-cycles have a nonidentity product of square one,
their supports meet in exactly two points and they agree on one
directed edge. The finite check is confined to the union of the two
supports, with unused letters added to reach six. -/
theorem three_cycle_pair_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 6 ≤ Fintype.card α) (f g : Perm α)
    (hf : f.IsThreeCycle) (hg : g.IsThreeCycle)
    (hs : (f*g)^2 = 1) (hne : f*g ≠ 1) :
    (f.support ∩ g.support).card = 2 ∧ ∃ a, f a = g a ∧ f a ≠ a := by
  classical
  let U := f.support ∪ g.support
  have hU : U.card ≤ 6 := by
    simpa only [hf.card_support,hg.card_support] using Finset.card_union_le f.support g.support
  obtain ⟨s, hsub, _, hsix⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U) hU
    (by simpa using hn)
  have hfs : (f.support : Set α) ⊆ {x | x ∈ s} :=
    fun x hx => hsub (Finset.mem_union_left _ hx)
  have hgs : (g.support : Set α) ⊆ {x | x ∈ s} :=
    fun x hx => hsub (Finset.mem_union_right _ hx)
  obtain ⟨f₀,hf₀⟩ := mem_range_ofSubtype_iff.mpr hfs
  obtain ⟨g₀,hg₀⟩ := mem_range_ofSubtype_iff.mpr hgs
  let p : Perm s →* Perm α := ofSubtype
  have he : p f₀ = f := hf₀
  have he' : p g₀ = g := hg₀
  have hv : (f₀*g₀)^2 = 1 := by
    apply (ofSubtype_injective (p := fun x => x ∈ s))
    change p ((f₀*g₀)^2) = p 1
    rw [map_pow,map_mul,he,he',map_one,hs]
  have hv' : f₀*g₀ ≠ 1 := by
    intro h
    have hh := congrArg p h
    rw [map_mul,he,he',map_one] at hh
    exact hne hh
  let E : s ≃ Fin 6 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hsix])
  let f₁ := E.permCongrHom f₀
  let g₁ := E.permCongrHom g₀
  have hfs₀ : f₀.support.card = 3 := by
    have h := hf.card_support
    rw [← he] at h
    change (ofSubtype f₀ : Perm α).support.card = 3 at h
    rw [support_ofSubtype, Finset.card_map] at h
    convert h using 1
    congr
    exact Subsingleton.elim _ _
  have hgs₀ : g₀.support.card = 3 := by
    have h := hg.card_support
    rw [← he'] at h
    change (ofSubtype g₀ : Perm α).support.card = 3 at h
    rw [support_ofSubtype, Finset.card_map] at h
    convert h using 1
    congr
    exact Subsingleton.elim _ _
  have hm₁ : f₁ ∈ threeCyclesSix := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp [smallPerms_eq], ?_⟩
    dsimp only [f₁]
    rw [relabel_support, Finset.card_map]
    exact hfs₀
  have hm₂ : g₁ ∈ threeCyclesSix := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp [smallPerms_eq], ?_⟩
    dsimp only [g₁]
    rw [relabel_support, Finset.card_map]
    exact hgs₀
  have hsq : (f₁*g₁)^2 = 1 := by
    simpa only [map_pow,map_mul,map_one,f₁,g₁] using congrArg E.permCongrHom hv
  have hn₁ : f₁*g₁ ≠ 1 := by
    intro h
    rw [← E.permCongrHom.map_mul, ← E.permCongrHom.map_one] at h
    exact hv' (E.permCongrHom.injective h)
  obtain ⟨hc,x,hx,hx'⟩ := threeCyclesSix_pair_check ⟨f₁,hm₁⟩ ⟨g₁,hm₂⟩ hsq hn₁
  change (f₁.support ∩ g₁.support).card = 2 at hc
  change f₁ x = g₁ x at hx
  change f₁ x ≠ x at hx'
  constructor
  · dsimp only [f₁,g₁] at hc
    rw [relabel_support, relabel_support, ← Finset.map_inter, Finset.card_map] at hc
    rw [← he, ← he']
    change ((ofSubtype f₀ : Perm α).support ∩ (ofSubtype g₀ : Perm α).support).card = _
    rw [support_ofSubtype, support_ofSubtype, ← Finset.map_inter, Finset.card_map]
    convert hc using 1
    congr <;> exact Subsingleton.elim _ _
  · let y := E.symm x
    have he₁ : f₁ x = E (f₀ y) := rfl
    have he₂ : g₁ x = E (g₀ y) := rfl
    have hey : f₀ y = g₀ y := E.injective (he₁.symm.trans (hx.trans he₂))
    have hny : f₀ y ≠ y := by
      intro hy
      rw [he₁, hy, show E y = x from E.apply_symm_apply x] at hx'
      exact hx' rfl
    refine ⟨y.1, ?_, ?_⟩
    · rw [← he, ← he']
      change ofSubtype f₀ y.1 = ofSubtype g₀ y.1
      rw [ofSubtype_apply_of_mem _ y.2, ofSubtype_apply_of_mem _ y.2, hey]
    · rw [← he]
      change ofSubtype f₀ y.1 ≠ y.1
      rw [ofSubtype_apply_of_mem _ y.2]
      exact fun h => hny (Subtype.ext h)

#print axioms three_cycle_pair_of_involution

end HS.AlmostSimple
