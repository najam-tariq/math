import NT.NetworkScience.DeletionOrdering.BucketCount
import NT.NetworkScience.DeletionOrdering.BarePairingCount
import NT.NetworkScience.DeletionOrdering.InternalSet

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace Match

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
  (color : A→I) (M : I→I→ℕ)

abbrev Route := ∀ i, Buckets.Assignment (X := Row color i) (fun j => Fin (M i j))

def dest (r : Route color M) (a : A) : I := (r (color a)).1 ⟨a,rfl⟩

abbrev Cell (r : Route color M) (i j : I) := {a : A // color a=i ∧ dest color M r a=j}

def cellEquivBucket (r : Route color M) (i j : I) :
    Cell color M r i j ≃ Buckets.Bucket (r i).1 j where
  toFun a := by
    rcases a with ⟨a,ha,hb⟩
    subst i
    exact ⟨⟨a,rfl⟩,hb⟩
  invFun a := by
    refine ⟨a.1.1,a.1.2,?_⟩
    obtain ⟨⟨a,h⟩,he⟩ := a
    change color a=i at h
    subst i
    exact he
  left_inv a := by
    rcases a with ⟨a,ha,hb⟩
    subst i
    rfl
  right_inv a := by
    rcases a with ⟨⟨a,h⟩,he⟩
    subst i
    rfl

lemma cell_card (r : Route color M) (i j : I) :
    Fintype.card (Cell color M r i j)=M i j := by
  rw [Fintype.card_congr (cellEquivBucket color M r i j),(r i).2 j,Fintype.card_fin]

/-- A table determines the sizes of bins in each row. Summing over
all row assignments contributes the usual product of multinomials. -/
theorem route_count_mul (hrow : ∀ i, Fintype.card (Row color i)=∑ j,M i j) :
    Fintype.card (Route color M)*(∏ i,∏ j,(M i j)!) =
      ∏ i,(Fintype.card (Row color i))! := by
  rw [Fintype.card_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hh : Fintype.card (Row color i)=∑ j,Fintype.card (Fin (M i j)) := by simpa using hrow i
  have he := Buckets.assignment_count_mul (X := Row color i) (fun j => Fin (M i j)) hh
  simpa only [Fintype.card_fin] using he

def routeOfFull (p : Full color M) : Route color M := fun i =>
  ⟨fun a => color (p.1 a.1),fun j => by
    let S := incidence color p.1 i j
    let e : {a : Row color i // color (p.1 a.1)=j} ≃ ↥S :=
      { toFun := fun a => ⟨a.1.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.1.2,a.2⟩⟩
        invFun := fun a =>
          let h := (Finset.mem_filter.mp a.2).2
          ⟨⟨a.1,h.1⟩,h.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change Fintype.card {a : Row color i // color (p.1 a.1)=j}=_
    rw [Fintype.card_congr e,Fintype.card_coe,Fintype.card_fin]
    exact p.2.counts i j⟩

@[simp] lemma dest_routeOfFull (p : Full color M) (a : A) :
    dest color M (routeOfFull color M p) a=color (p.1 a) := rfl

lemma routeOfFull_eq_iff (p : Full color M) (r : Route color M) :
    routeOfFull color M p=r ↔ ∀ a, color (p.1 a)=dest color M r a := by
  constructor
  · intro h a
    exact congrArg (fun r => dest color M r a) h
  · intro h
    funext i
    apply Subtype.ext
    funext a
    rcases a with ⟨a,ha⟩
    change color a=i at ha
    subst i
    exact h a

#print axioms route_count_mul
#print axioms routeOfFull_eq_iff

end Match
end
end Newman
