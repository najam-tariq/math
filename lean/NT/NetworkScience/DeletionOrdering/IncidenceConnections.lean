import NT.NetworkScience.DeletionOrdering.IncidenceRoutes

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace Match

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]
  {color : A→I} {M : I→I→ℕ}

abbrev Upper (I : Type*) [LT I] := {z : I×I // z.1 < z.2}

/-- Each diagonal cell has a one-type matching; each off-diagonal
pair of cells has one bijection, with the reverse forced. -/
abbrev Connections (r : Route color M) :=
  (∀ i, Bare (Cell color M r i i)) ×
    (∀ z : Upper I, Cell color M r z.1.1 z.1.2 ≃ Cell color M r z.1.2 z.1.1)

abbrev GivenRoute (r : Route color M) := {p : Full color M // routeOfFull color M p=r}

namespace Connections
variable {r : Route color M} (c : Connections r)

def oriented (i j : I) : Cell color M r i j ≃ Cell color M r j i :=
  if h : i=j then (by subst j; exact (c.1 i).1)
  else if hlt : i < j then c.2 ⟨(i,j),hlt⟩
  else (c.2 ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩).symm

@[simp] lemma oriented_same (i : I) : c.oriented i i=(c.1 i).1 := by
  unfold oriented
  rw [dif_pos rfl]

lemma oriented_lt {i j : I} (h : i < j) : c.oriented i j=c.2 ⟨(i,j),h⟩ := by
  unfold oriented
  rw [dif_neg h.ne,dif_pos h]

lemma oriented_gt {i j : I} (h : j < i) : c.oriented i j=(c.2 ⟨(j,i),h⟩).symm := by
  unfold oriented
  rw [dif_neg h.ne',dif_neg (not_lt_of_ge h.le)]

lemma oriented_back (i j : I) (a : Cell color M r i j) :
    c.oriented j i (c.oriented i j a)=a := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [oriented_lt _ h,oriented_gt _ h,Equiv.symm_apply_apply]
  · simp only [oriented_same]
    exact (c.1 i).2.involutive a
  · rw [oriented_gt _ h,oriented_lt _ h,Equiv.apply_symm_apply]

def mate (a : A) : A :=
  (c.oriented (color a) (dest color M r a) ⟨a,rfl,rfl⟩).1

lemma mate_on_cell {i j : I} (a : Cell color M r i j) :
    c.mate a.1=(c.oriented i j a).1 := by
  rcases a with ⟨a,hi,hj⟩
  subst i
  subst j
  rfl

lemma mate_color (a : A) : color (c.mate a)=dest color M r a :=
  (c.oriented (color a) (dest color M r a) ⟨a,rfl,rfl⟩).2.1

lemma mate_involutive : Function.Involutive c.mate := by
  intro a
  let x : Cell color M r (color a) (dest color M r a) := ⟨a,rfl,rfl⟩
  let y := c.oriented (color a) (dest color M r a) x
  change c.mate y.1=a
  rw [mate_on_cell,oriented_back]

lemma mate_noFixed (a : A) : c.mate a ≠ a := by
  intro h
  have he : color a=dest color M r a := (congrArg color h).symm.trans (c.mate_color a)
  let x : Cell color M r (color a) (color a) := ⟨a,rfl,he.symm⟩
  have hx := c.mate_on_cell x
  rw [oriented_same] at hx
  exact (c.1 (color a)).2.noFixed x (Subtype.ext (hx.symm.trans h))

def matePerm : Equiv.Perm A :=
  ⟨c.mate,c.mate,c.mate_involutive,c.mate_involutive⟩

def toFull : Full color M :=
  ⟨c.matePerm,c.mate_involutive,c.mate_noFixed,fun i j => by
    unfold incidence
    change (Finset.univ.filter (fun a => color a=i ∧ color (c.mate a)=j)).card=_
    simp_rw [mate_color]
    rw [← Fintype.card_subtype]
    exact cell_card color M r i j⟩

def toGiven : GivenRoute r :=
  ⟨c.toFull,(routeOfFull_eq_iff color M c.toFull r).2 c.mate_color⟩

end Connections
namespace GivenRoute

variable {r : Route color M} (p : GivenRoute r)

lemma mate_color (a : A) : color (p.1.1 a)=dest color M r a :=
  (routeOfFull_eq_iff color M p.1 r).mp p.2 a

def cellPerm (i j : I) : Cell color M r i j ≃ Cell color M r j i where
  toFun a := ⟨p.1.1 a.1,(p.mate_color a.1).trans a.2.2,
    (p.mate_color (p.1.1 a.1)).symm.trans ((congrArg color (p.1.2.involutive a.1)).trans a.2.1)⟩
  invFun a := ⟨p.1.1 a.1,(p.mate_color a.1).trans a.2.2,
    (p.mate_color (p.1.1 a.1)).symm.trans ((congrArg color (p.1.2.involutive a.1)).trans a.2.1)⟩
  left_inv a := Subtype.ext (p.1.2.involutive a.1)
  right_inv a := Subtype.ext (p.1.2.involutive a.1)

def ofMatching : Connections r :=
  ⟨fun i => ⟨p.cellPerm i i,fun a => Subtype.ext (p.1.2.involutive a.1),
    fun a h => p.1.2.noFixed _ (congrArg Subtype.val h)⟩,
    fun z => p.cellPerm z.1.1 z.1.2⟩

lemma fromMatching_oriented (i j : I) (a : Cell color M r i j) :
    (p.ofMatching.oriented i j a).1=p.1.1 a.1 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Connections.oriented_lt _ h]
    rfl
  · rw [Connections.oriented_same]
    rfl
  · rw [Connections.oriented_gt _ h]
    rfl

def equivConnections : GivenRoute r ≃ Connections r where
  toFun := ofMatching
  invFun := Connections.toGiven
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro a
    exact fromMatching_oriented p (color a) (dest color M r a) ⟨a,rfl,rfl⟩
  right_inv c := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      apply Equiv.ext
      intro a
      apply Subtype.ext
      change c.mate a.1=((c.1 i).1 a).1
      rw [c.mate_on_cell,Connections.oriented_same]
    · funext z
      apply Equiv.ext
      intro a
      apply Subtype.ext
      change c.mate a.1=(c.2 z a).1
      rw [c.mate_on_cell,Connections.oriented_lt _ z.2]

end GivenRoute

#print axioms GivenRoute.equivConnections

end Match
end
end Newman
