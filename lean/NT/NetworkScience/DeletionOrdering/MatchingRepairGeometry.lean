import NT.NetworkScience.DeletionOrdering.MatchingDefectMoment

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Match

variable {A V : Type*} [Fintype A]

/-- Closed owner neighborhood in the matching, ignoring multiplicity. -/
def nearOwners (owner : A→V) (p : Bare A) (u : V) : Finset V :=
  insert u ((ownerStubs owner u).image (fun a => owner (p.1 a)))

lemma mem_nearOwners (owner : A→V) (p : Bare A) (u v : V) :
    v∈nearOwners owner p u ↔ v=u ∨ ∃ a, owner a=u ∧ owner (p.1 a)=v := by
  simp [nearOwners,ownerStubs]

lemma nearOwners_symm (owner : A→V) (p : Bare A) {u v : V} :
    v∈nearOwners owner p u → u∈nearOwners owner p v := by
  rw [mem_nearOwners,mem_nearOwners]
  rintro (h|⟨a,ha,hb⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨p.1 a,hb,(congrArg owner (p.2.involutive a)).trans ha⟩

lemma nearOwners_card_le (owner : A→V) (p : Bare A) {D : ℕ}
    (hD : ∀ v,(ownerStubs owner v).card≤D) (u : V) :
    (nearOwners owner p u).card≤D+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans (hD _)) _)

def repairZone (owner : A→V) (p : Bare A) (a : A) : Finset V :=
  nearOwners owner p (owner a) ∪ nearOwners owner p (owner (p.1 a))

structure Repairable (owner : A→V) (p : Bare A) (a c : A) : Prop where
  good : ¬badStub owner p c
  start_far : owner c∉repairZone owner p a
  end_far : owner (p.1 c)∉repairZone owner p a

namespace Repairable

def repaired (p : Bare A) (a c : A) : Bare A := swapBare p (p.1 a) c

variable {owner : A→V} {p : Bare A} {a c : A} (H : Repairable owner p a c)
include H

lemma sep₁ : owner c∉nearOwners owner p (owner a) :=
  fun h => H.start_far (Finset.mem_union_left _ h)

lemma sep₂ : owner c∉nearOwners owner p (owner (p.1 a)) :=
  fun h => H.start_far (Finset.mem_union_right _ h)

lemma sep₃ : owner (p.1 c)∉nearOwners owner p (owner a) :=
  fun h => H.end_far (Finset.mem_union_left _ h)

lemma sep₄ : owner (p.1 c)∉nearOwners owner p (owner (p.1 a)) :=
  fun h => H.end_far (Finset.mem_union_right _ h)

lemma c_ne_a : c≠a := fun h => H.sep₁ ((mem_nearOwners owner p _ _).mpr (Or.inl (congrArg owner h)))
lemma c_ne_b : c≠p.1 a := fun h => H.sep₂ ((mem_nearOwners owner p _ _).mpr (Or.inl (congrArg owner h)))
lemma d_ne_a : p.1 c≠a := fun h => H.sep₃ ((mem_nearOwners owner p _ _).mpr (Or.inl (congrArg owner h)))
lemma d_ne_b : p.1 c≠p.1 a := fun h => H.sep₄ ((mem_nearOwners owner p _ _).mpr (Or.inl (congrArg owner h)))

lemma mate_a : (repaired p a c).1 a=c :=
  swapBare_partner rfl c (p.2.noFixed a).symm H.c_ne_a.symm

lemma mate_c : (repaired p a c).1 c=a := by
  exact (congrArg ((repaired p a c).1) H.mate_a).symm.trans ((repaired p a c).2.involutive a)

lemma mate_b : (repaired p a c).1 (p.1 a)=p.1 c := by
  rw [repaired,swapBare_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne H.d_ne_b (p.2.noFixed c)]

lemma mate_d : (repaired p a c).1 (p.1 c)=p.1 a := by
  exact (congrArg ((repaired p a c).1) H.mate_b).symm.trans ((repaired p a c).2.involutive (p.1 a))

lemma good_endpoints :
    ∀ x∈swapSupport p (p.1 a) c, ¬badStub owner (repaired p a c) x := by
  let q := repaired p a c
  let S := swapSupport p (p.1 a) c
  have hS (x : A) : x∈S ↔ x=a ∨ x=p.1 a ∨ x=c ∨ x=p.1 c := by
    simp only [S,swapSupport,Finset.mem_insert,Finset.mem_singleton,p.2.involutive a]
    tauto
  have hsep₁ : owner c≠owner a := fun h => H.sep₁ ((mem_nearOwners owner p _ _).mpr (Or.inl h))
  have hsep₂ : owner c≠owner (p.1 a) := fun h => H.sep₂ ((mem_nearOwners owner p _ _).mpr (Or.inl h))
  have hsep₃ : owner (p.1 c)≠owner a := fun h => H.sep₃ ((mem_nearOwners owner p _ _).mpr (Or.inl h))
  have hsep₄ : owner (p.1 c)≠owner (p.1 a) := fun h => H.sep₄ ((mem_nearOwners owner p _ _).mpr (Or.inl h))
  have hcd : owner (p.1 c)≠owner c := fun h => H.good (Or.inl h)
  have ha : q.1 a=c := H.mate_a
  have hb : q.1 (p.1 a)=p.1 c := H.mate_b
  have hc : q.1 c=a := H.mate_c
  have hd : q.1 (p.1 c)=p.1 a := H.mate_d
  have hfar (x : A) (hx : x∈S) :
      owner (q.1 x)∉nearOwners owner p (owner x) := by
    rcases (hS x).mp hx with rfl|rfl|rfl|rfl
    · rw [ha]
      exact H.sep₁
    · rw [hb]
      exact H.sep₄
    · rw [hc]
      exact fun h => H.sep₁ (nearOwners_symm owner p h)
    · rw [hd]
      exact fun h => H.sep₄ (nearOwners_symm owner p h)
  intro x hx hxBad
  have hxS : x∈S := hx
  have hxFar := hfar x hxS
  rcases hxBad with hLoop|⟨y,hyx,hyOwn,hyEnd⟩
  · exact hxFar ((mem_nearOwners owner p _ _).mpr (Or.inl hLoop))
  · by_cases hy : y∈S
    · have xx := (hS x).mp hxS
      have yy := (hS y).mp hy
      rcases xx with rfl|rfl|rfl|rfl <;>
        rcases yy with rfl|rfl|rfl|rfl <;> grind
    · have hh : q.1 y=p.1 y := swapBare_outside p (p.1 a) c y hy
      exact hxFar ((mem_nearOwners owner p _ _).mpr (Or.inr ⟨y,hyOwn,(congrArg owner hh).symm.trans hyEnd⟩))

lemma defect_subset :
    badStubs owner (repaired p a c)⊆badStubs owner p := by
  intro x hx
  simp only [badStubs,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
  let q := repaired p a c
  let S := swapSupport p (p.1 a) c
  have hnx : x∉S := fun h => H.good_endpoints x h hx
  have he : q.1 x=p.1 x := swapBare_outside p (p.1 a) c x hnx
  rcases hx with h|⟨y,hyx,hyOwn,hyEnd⟩
  · exact Or.inl ((congrArg owner he).symm.trans h)
  · have hny : y∉S := fun hn =>
      H.good_endpoints y hn (Or.inr ⟨x,hyx.symm,hyOwn.symm,hyEnd.symm⟩)
    have hy : q.1 y=p.1 y := swapBare_outside p (p.1 a) c y hny
    exact Or.inr ⟨y,hyx,hyOwn,(congrArg owner hy).symm.trans (hyEnd.trans (congrArg owner he))⟩

lemma defect_strict (ha : badStub owner p a) :
    defectCount owner (repaired p a c)<defectCount owner p := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨H.defect_subset,?_⟩
  intro he
  have hn : a∈badStubs owner p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  rw [← he] at hn
  exact H.good_endpoints a (by simp [swapSupport,p.2.involutive a]) (Finset.mem_filter.mp hn).2

lemma reverse_near (ha : badStub owner p a) :
    owner (p.1 a)∈nearOwners owner (repaired p a c) (owner a) := by
  rw [mem_nearOwners]
  by_cases hloop : owner (p.1 a)=owner a
  · exact Or.inl hloop
  rcases ha with h|⟨x,hxa,hox,hxe⟩
  · exact (hloop h).elim
  have hxb : x≠p.1 a := fun h => hloop (h ▸ hox)
  have hxc : x≠c := fun h => H.sep₁ ((mem_nearOwners owner p _ _).mpr (Or.inl (h ▸ hox)))
  have hxd : x≠p.1 c := fun h => H.sep₃ ((mem_nearOwners owner p _ _).mpr (Or.inl (h ▸ hox)))
  have hx : x∉swapSupport p (p.1 a) c := by simp [swapSupport,hxa,hxb,hxc,hxd,p.2.involutive a]
  exact Or.inr ⟨x,hox,(congrArg owner (swapBare_outside p (p.1 a) c x hx)).trans hxe⟩

end Repairable

#print axioms Repairable.defect_strict
#print axioms Repairable.reverse_near

end Match
end
end Newman
