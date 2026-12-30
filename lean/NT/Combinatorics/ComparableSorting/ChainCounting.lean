import NT.Combinatorics.ComparableSorting.CountingInjection
import Mathlib.Data.Sigma.Order
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Order.Interval.Finset.Fin

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] (s : I → ℕ)

abbrev Chains (s : I → ℕ) := Σ i : I, Fin (s i)

theorem compare_chains_iff (x y : Chains s) : Comparable x y ↔ x.1=y.1 := by
  constructor
  · intro h
    rcases h with h | h
    · exact (Sigma.le_def.mp h).choose
    · exact (Sigma.le_def.mp h).choose.symm
  · obtain ⟨i,u⟩ := x
    obtain ⟨j,v⟩ := y
    intro h
    change i=j at h
    subst j
    rcases le_total u v with huv | huv
    · exact Or.inl (Sigma.mk_le_mk_iff.mpr huv)
    · exact Or.inr (Sigma.mk_le_mk_iff.mpr huv)

def chainPermRestriction (π : SupportedPermutations (Chains s)) (i : I) :
    Equiv.Perm (Fin (s i)) := by
  let map (u : Fin (s i)) :=
    let x := π.val ⟨i,u⟩
    let he : x.1=i := ((compare_chains_iff s _ _).mp (π.property ⟨i,u⟩)).symm
    (congrArg (fun t => Fin (s t)) he) ▸ x.2
  have he (u : Fin (s i)) : (⟨i,map u⟩ : Chains s)=π.val ⟨i,u⟩ := by
    let x := π.val ⟨i,u⟩
    have h : x.1=i := ((compare_chains_iff s _ _).mp (π.property ⟨i,u⟩)).symm
    change (⟨i,(congrArg (fun t => Fin (s t)) h) ▸ x.2⟩ : Chains s)=x
    rcases x with ⟨j,v⟩
    change j=i at h
    subst j
    rfl
  refine Equiv.ofBijective map ⟨?_,?_⟩
  · intro u v h
    have hu : (⟨i,u⟩ : Chains s)=⟨i,v⟩ := π.val.injective ((he u).symm.trans
      ((congrArg (Sigma.mk i) h).trans (he v)))
    exact Sigma.mk.inj_iff.mp hu |>.2.eq
  · intro u
    let x : Chains s := π.val.symm ⟨i,u⟩
    have hx : π.val x=⟨i,u⟩ := π.val.apply_symm_apply _
    have h : x.1=i := ((compare_chains_iff s x (π.val x)).mp (π.property x)).trans (congrArg Sigma.fst hx)
    rcases x with ⟨j,v⟩
    change j=i at h
    subst j
    refine ⟨v,?_⟩
    exact (Sigma.mk.inj_iff.mp ((he v).trans hx)).2.eq

theorem chainPermRestriction_apply (π : SupportedPermutations (Chains s))
    (i : I) (u : Fin (s i)) :
    (⟨i,chainPermRestriction s π i u⟩ : Chains s)=π.val ⟨i,u⟩ := by
  let x := π.val ⟨i,u⟩
  have h : x.1=i := ((compare_chains_iff s _ _).mp (π.property ⟨i,u⟩)).symm
  change (⟨i,(congrArg (fun t => Fin (s t)) h) ▸ x.2⟩ : Chains s)=x
  rcases x with ⟨j,v⟩
  change j=i at h
  subst j
  rfl

def chainPermEquiv : SupportedPermutations (Chains s) ≃ (∀ i : I, Equiv.Perm (Fin (s i))) where
  toFun := chainPermRestriction s
  invFun r := ⟨Equiv.sigmaCongrRight r,fun x => (compare_chains_iff s _ _).mpr rfl⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,u⟩
    exact chainPermRestriction_apply s π i u
  right_inv r := by
    funext i
    apply Equiv.ext
    intro u
    exact (Sigma.mk.inj_iff.mp (chainPermRestriction_apply s _ i u)).2.eq

theorem chains_permanent :
    (comparableMatrix (Chains s)).permanent=∏ i, (s i).factorial := by
  rw [comparablePermanent_card,Nat.card_congr (chainPermEquiv s),Nat.card_eq_fintype_card,
    Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_fin]

private theorem monotone_perm_fin_eq_refl {k : ℕ} (p : Equiv.Perm (Fin k))
    (h : StrictMono p) : p=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  have he : (Iio i).map p.toEmbedding=Iio (p i) := by
    ext j
    constructor
    · intro hj
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_Iio.mpr (h (Finset.mem_Iio.mp ht))
    · intro hj
      refine Finset.mem_map.mpr ⟨p.symm j,?_ ,p.apply_symm_apply _⟩
      apply Finset.mem_Iio.mpr
      apply h.lt_iff_lt.mp
      rw [p.apply_symm_apply]
      exact Finset.mem_Iio.mp hj
  have hc := congrArg Finset.card he
  simp only [Finset.card_map,Fin.card_Iio] at hc
  exact (Fin.ext hc).symm

def recoverChains (x : Extensions (Chains s) × SupportedPermutations (Chains s)) :
    Ranks (Chains s) := x.2.val.trans x.1.val

/-- A ranking determines its sorted extension uniquely for disjoint
chains. The difference of any two compatible within-chain permutations
would be strictly increasing on a finite chain, hence the identity. -/
theorem recoverChains_injective : Function.Injective (recoverChains s) := by
  intro a b h
  have het (z : Chains s) : a.1.val z=b.1.val ((a.2.val.symm.trans b.2.val) z) := by
    have hh := DFunLike.congr_fun h (a.2.val.symm z)
    simpa [recoverChains] using hh
  let ρ := a.2.val.symm.trans b.2.val
  have htag (z : Chains s) : z.1=(ρ z).1 := by
    have ha := (compare_chains_iff s _ _).mp (a.2.property (a.2.val.symm z))
    have hb := (compare_chains_iff s _ _).mp (b.2.property (a.2.val.symm z))
    have hh : (a.2.val.symm z).1=z.1 := by simpa using ha
    exact hh.symm.trans hb
  let r : SupportedPermutations (Chains s) := ⟨ρ,fun z => (compare_chains_iff s _ _).mpr (htag z)⟩
  have hr (i : I) : chainPermRestriction s r i=Equiv.refl _ := by
    apply monotone_perm_fin_eq_refl
    intro u v huv
    have hj (w : Fin (s i)) :
        a.1.val ⟨i,w⟩=b.1.val ⟨i,chainPermRestriction s r i w⟩ := by
      rw [chainPermRestriction_apply]
      exact het _
    have hl : b.1.val ⟨i,chainPermRestriction s r i u⟩ <
        b.1.val ⟨i,chainPermRestriction s r i v⟩ := by
      rw [← hj,← hj]
      exact a.1.property _ _ (Sigma.mk_lt_mk_iff.mpr huv)
    by_contra! hn
    have hh := b.1.property _ _ (Sigma.mk_lt_mk_iff.mpr
      (lt_of_le_of_ne hn (fun hEq => hl.ne (congrArg (fun w => b.1.val ⟨i,w⟩) hEq.symm))))
    exact (not_lt_of_gt hl) hh
  have hId (z : Chains s) : ρ z=z := by
    obtain ⟨i,u⟩ := z
    rw [← chainPermRestriction_apply s r i u,hr]
    rfl
  apply Prod.ext
  · apply Subtype.ext
    apply Equiv.ext
    intro z
    exact (het z).trans (congrArg b.1.val (hId z))
  · apply Subtype.ext
    apply Equiv.ext
    intro z
    have hh := hId (a.2.val z)
    change b.2.val (a.2.val.symm (a.2.val z))=a.2.val z at hh
    simpa only [Equiv.symm_apply_apply] using hh.symm

theorem chains_extension_count_mul :
    extensionCount (Chains s)*(∏ i,(s i).factorial)=(Fintype.card (Chains s)).factorial := by
  have hlo := factorial_le_extensions_mul_permanent (A:=Chains s)
  rw [chains_permanent] at hlo
  apply le_antisymm _ hlo
  have h := Nat.card_le_card_of_injective (recoverChains s) (recoverChains_injective s)
  rw [Nat.card_prod,← extensionCount,← comparablePermanent_card,chains_permanent] at h
  have hr : Nat.card (Ranks (Chains s))=(Fintype.card (Chains s)).factorial := by
    let e := Fintype.equivFin (Chains s)
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm),
      Nat.card_eq_fintype_card,Fintype.card_perm]
  rwa [hr] at h

#print axioms chains_permanent
#print axioms chains_extension_count_mul

end
end ComparableSorting
