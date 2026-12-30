import NT.AlgebraicGeometry.CechCohomology.Omissions

open Set

namespace SerreFAC
noncomputable section
open scoped Classical

variable {I : Type*} [LinearOrder I]

abbrev At (F : Omissions I) := ↥{e | Retained F e} → ℤ

def omitLe (F G : Omissions I) : Prop := ∀ a, F a⊆G a

def project {F G : Omissions I} (h : omitLe F G) : At F →+ At G where
  toFun := fun x e => x ⟨e.val,retained_anti h e.property⟩
  map_zero' := rfl
  map_add' := by intros; rfl

def extend (F : Omissions I) : At F →+ (Edge I → ℤ) where
  toFun := fun x e => if h : Retained F e then x ⟨e,h⟩ else 0
  map_zero' := by ext e; by_cases h : Retained F e <;> simp [h]
  map_add' := by intro x y; ext e; by_cases h : Retained F e <;> simp [h]

def quotientMap (F : Omissions I) : At F →+ EdgeQuotient I :=
  (QuotientAddGroup.mk' (killable I)).comp (extend F)

theorem quotientMap_compatible {F G : Omissions I} (h : omitLe F G) (x : At F) :
    quotientMap G (project h x) = quotientMap F x := by
  let d := extend G (project h x)-extend F x
  have hd : d ∈ killable I := by
    refine ⟨G,fun e he => ?_⟩
    change extend G (project h x) e-extend F x e=0
    simp [extend,project,he,retained_anti h he]
  have hq : QuotientAddGroup.mk' (killable I) d=0 := (QuotientAddGroup.eq_zero_iff d).mpr hd
  change QuotientAddGroup.mk' (killable I) (extend G (project h x)-extend F x)=0 at hq
  rw [map_sub,sub_eq_zero] at hq
  exact hq

theorem quotientMap_eq_iff {F G : Omissions I} (x : At F) (y : At G) :
    quotientMap F x = quotientMap G y ↔
      ∃ (H : Omissions I) (hF : omitLe F H) (hG : omitLe G H), project hF x=project hG y := by
  constructor
  · intro h
    have hd : (extend F x-extend G y)∈killable I := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' (killable I) (extend F x-extend G y)=0
      rw [map_sub,sub_eq_zero]
      exact h
    obtain ⟨K,hK⟩ := hd
    let H : Omissions I := fun a => F a ∪ G a ∪ K a
    have hF : omitLe F H := fun _ => Finset.subset_union_left.trans Finset.subset_union_left
    have hG : omitLe G H := fun _ => Finset.subset_union_right.trans Finset.subset_union_left
    refine ⟨H,hF,hG,?_⟩
    funext e
    have hKH : omitLe K H := fun _ => Finset.subset_union_right
    have heK : Retained K e.val := retained_anti hKH e.property
    have heF := retained_anti hF e.property
    have heG := retained_anti hG e.property
    have hh := hK e.val heK
    change extend F x e.val-extend G y e.val=0 at hh
    simpa only [extend,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dif_pos heF,dif_pos heG,
      sub_eq_zero,project] using hh
  · rintro ⟨H,hF,hG,he⟩
    rw [← quotientMap_compatible hF x,← quotientMap_compatible hG y,he]

def none : Omissions I := fun _ => ∅

theorem retained_none (e : Edge I) : Retained (none : Omissions I) e := by simp [Retained,none]

def allCoordinates : (Edge I → ℤ) →+ At (none : Omissions I) where
  toFun := fun x e => x e.val
  map_zero' := rfl
  map_add' := by intros; rfl

theorem extend_none (x : Edge I → ℤ) :
    extend (none : Omissions I) (allCoordinates x) = x := by
  funext e
  simp [extend,allCoordinates,retained_none e]

theorem quotientMap_none_surjective :
    Function.Surjective (quotientMap (none : Omissions I)) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (killable I) z
  exact ⟨allCoordinates x,congrArg (QuotientAddGroup.mk' (killable I)) (extend_none x)⟩

/-- The all-one class really never becomes zero under a restriction
from the all-retained stage. -/
theorem all_ones_survives [Uncountable I] (G : Omissions I)
    (h : omitLe (none : Omissions I) G) :
    project h (allCoordinates (ones I)) ≠ 0 := by
  intro hz
  apply ones_nonzero (I := I)
  have he := (quotientMap_compatible h (allCoordinates (ones I))).symm.trans
    (congrArg (quotientMap G) hz)
  change QuotientAddGroup.mk' (killable I) (extend none (allCoordinates (ones I))) =
    quotientMap G 0 at he
  rwa [extend_none,map_zero] at he

#print axioms quotientMap_eq_iff
#print axioms all_ones_survives

end
end SerreFAC
