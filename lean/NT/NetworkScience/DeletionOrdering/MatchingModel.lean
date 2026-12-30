import NT.NetworkScience.DeletionOrdering.Pairing

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Match

/-- Count a set under a bijection that carries its predicate exactly. -/
theorem count_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (p : A→Prop) (q : B→Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  simpa only [← Fintype.card_subtype] using Fintype.card_congr (Equiv.subtypeEquiv e h)

variable {A I : Type*} [Fintype A] [DecidableEq I]

def incidence (color : A→I) (p : Equiv.Perm A) (i j : I) : Finset A :=
  Finset.univ.filter (fun a => color a=i ∧ color (p a)=j)

/-- Matchings are actual involutive, fixed-point-free permutations of
labeled stubs. Incidence counts oriented stubs, hence a diagonal edge
contributes twice to its block. -/
structure Valid (color : A→I) (M : I→I→ℕ) (p : Equiv.Perm A) : Prop where
  involutive : Function.Involutive p
  noFixed : ∀ a, p a≠a
  counts : ∀ i j, (incidence color p i j).card=M i j

def Full (color : A→I) (M : I→I→ℕ) := {p : Equiv.Perm A // Valid color M p}

instance (color : A→I) (M : I→I→ℕ) : Fintype (Full color M) :=
  Fintype.ofFinite (Subtype _)

/-- Relabel a matching by any permutation of the labeled stubs. -/
def relabel (e p : Equiv.Perm A) : Equiv.Perm A := (e.symm.trans p).trans e

@[simp] lemma relabel_apply (e p : Equiv.Perm A) (x : A) :
    relabel e p x = e (p (e.symm x)) := rfl

lemma relabel_cancel (e p : Equiv.Perm A) : relabel e.symm (relabel e p)=p := by
  ext a
  simp

lemma valid_relabel {color : A→I} {M : I→I→ℕ} {p : Equiv.Perm A}
    (hp : Valid color M p) (e : Equiv.Perm A) (he : ∀ a, color (e a)=color a) :
    Valid color M (relabel e p) where
  involutive := fun a => by simpa using congrArg e (hp.involutive (e.symm a))
  noFixed := fun a h => by
    apply hp.noFixed (e.symm a)
    simpa using congrArg e.symm h
  counts i j := by
    rw [← hp.counts i j]
    symm
    unfold incidence
    apply count_equiv e
    intro a
    simp [he]

/-- A revealed history locks both endpoints of every explored pair.
The reference records those exact pairs and certifies feasibility. -/
structure History (color : A→I) (M : I→I→ℕ) where
  reference : Full color M
  locked : Finset A
  closed : ∀ a∈locked, reference.1 a∈locked

namespace History

variable {color : A→I} {M : I→I→ℕ} (H : History color M)

def Completion := {p : Full color M // ∀ a∈H.locked, p.1 a=H.reference.1 a}

instance : Fintype H.Completion := Fintype.ofFinite (Subtype _)
instance : Nonempty H.Completion := ⟨⟨H.reference,fun _ _ => rfl⟩⟩

def perm (p : H.Completion) : Equiv.Perm A := p.1.1
lemma valid (p : H.Completion) : Valid color M (H.perm p) := p.1.2
lemma agrees (p : H.Completion) {a : A} (ha : a∈H.locked) :
    H.perm p a=H.reference.1 a := p.2 a ha

lemma partner_unlocked (p : H.Completion) {a : A} (ha : a∉H.locked) :
    H.perm p a∉H.locked := by
  intro hb
  apply ha
  have hc := H.closed _ hb
  rwa [← H.agrees p hb, (H.valid p).involutive a] at hc

/-- Color-preserving relabelings fixing the locked stubs biject
the completions of the very same history. -/
def relabelEquiv (e : Equiv.Perm A) (he : ∀ a, color (e a)=color a)
    (hfix : ∀ a∈H.locked, e a=a) : H.Completion ≃ H.Completion where
  toFun p :=
    ⟨⟨relabel e (H.perm p),valid_relabel (H.valid p) e he⟩,fun a ha => by
      have hs : e.symm a=a := e.symm_apply_eq.mpr (hfix a ha).symm
      simpa only [relabel_apply,hs,H.agrees p ha] using hfix _ (H.closed a ha)⟩
  invFun p :=
    ⟨⟨relabel e.symm (H.perm p),valid_relabel (H.valid p) e.symm (fun a => by simpa using (he (e.symm a)).symm)⟩,
      fun a ha => by
      have hs : e.symm (H.reference.1 a)=H.reference.1 a :=
        e.symm_apply_eq.mpr (hfix _ (H.closed a ha)).symm
      simpa only [relabel_apply,Equiv.symm_symm,hfix a ha,H.agrees p ha] using hs⟩
  left_inv p := Subtype.ext (Subtype.ext (relabel_cancel e (H.perm p)))
  right_inv p := Subtype.ext (Subtype.ext (relabel_cancel e.symm (H.perm p)))

@[simp] lemma relabelEquiv_perm (e : Equiv.Perm A) (he : ∀ a, color (e a)=color a)
    (hfix : ∀ a∈H.locked, e a=a) (p : H.Completion) :
    H.perm (H.relabelEquiv e he hfix p) = relabel e (H.perm p) := rfl

def freeType (i : I) : Finset A :=
  Finset.univ.filter (fun a => a∉H.locked ∧ color a=i)

def lockedCount (i j : I) : ℕ :=
  (H.locked.filter (fun a => color a=i ∧ color (H.reference.1 a)=j)).card

def freeCount (i j : I) : ℕ := M i j - H.lockedCount i j

def freeIncidence (p : H.Completion) (i j : I) : Finset A :=
  (H.freeType i).filter (fun a => color (H.perm p a)=j)

lemma freeIncidence_card (p : H.Completion) (i j : I) :
    (H.freeIncidence p i j).card=H.freeCount i j := by
  have he : H.freeIncidence p i j = (incidence color (H.perm p) i j) \ H.locked := by
    ext a
    simp [freeIncidence,freeType,incidence,and_assoc,and_left_comm,and_comm]
  have hlock : H.locked ∩ incidence color (H.perm p) i j =
      (H.locked.filter (fun a => color a=i ∧ color (H.reference.1 a)=j)) := by
    ext a
    constructor
    · intro ha
      simp only [Finset.mem_inter,incidence,Finset.mem_filter,Finset.mem_univ,true_and] at ha
      exact Finset.mem_filter.mpr ⟨ha.1,ha.2.1,by simpa only [H.agrees p ha.1] using ha.2.2⟩
    · intro ha
      have hh := Finset.mem_filter.mp ha
      simp [incidence,hh.1,hh.2.1,hh.2.2,H.agrees p hh.1]
  rw [freeCount,lockedCount,he,Finset.card_sdiff,hlock,(H.valid p).counts]

lemma freeCount_le (i j : I) : H.freeCount i j ≤ (H.freeType i).card := by
  let p : H.Completion := Classical.choice inferInstance
  rw [← H.freeIncidence_card p]
  exact Finset.card_filter_le _ _

end History

end Match

end
end Newman
