import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

namespace ComparableSorting

open Finset
open scoped BigOperators

variable {A : Type*} [PartialOrder A] [DecidableEq A] {n : ℕ}

abbrev Ranking (A : Type*) (n : ℕ) := A ≃ Fin n

def value (f : Ranking A n) (x : A) : ℕ := (f x).val

def Inversion (f : Ranking A n) (x y : A) : Prop :=
  x<y ∧ value f y<value f x

def BestInversion (f : Ranking A n) (x y : A) : Prop :=
  Inversion f x y ∧ ∀ i j, Inversion f i j →
    value f i-value f j ≤ value f x-value f y

def swapRanks (f : Ranking A n) (x y : A) : Ranking A n :=
  (Equiv.swap x y).trans f

@[simp] theorem swapped_left (f : Ranking A n) (x y : A) :
    value (swapRanks f x y) x=value f y := by simp [swapRanks,value]

@[simp] theorem swapped_right (f : Ranking A n) (x y : A) :
    value (swapRanks f x y) y=value f x := by simp [swapRanks,value]

theorem swapped_other (f : Ranking A n) {x y z : A} (hzx : z≠x) (hzy : z≠y) :
    value (swapRanks f x y) z=value f z := by simp [swapRanks,value,Equiv.swap_apply_of_ne_of_ne hzx hzy]

def BelowBound (f : Ranking A n) (p : A) (t : ℕ) : Prop :=
  ∀ z, z<p → value f z≤t

def AboveBound (f : Ranking A n) (p : A) (t : ℕ) : Prop :=
  ∀ z, p<z → t≤value f z

/-- An inversion swap cannot increase the maximum rank in a strict
lower ideal. The formulation with every element handles empty ideals. -/
theorem belowBound_swap {f : Ranking A n} {x y p : A} {t : ℕ}
    (h : Inversion f x y) (hb : BelowBound f p t) :
    BelowBound (swapRanks f x y) p t := by
  intro z hz
  by_cases h₁ : z=x
  · subst z
    rw [swapped_left]
    exact h.2.le.trans (hb x hz)
  · by_cases h₂ : z=y
    · subst z
      rw [swapped_right]
      exact hb x (h.1.trans hz)
    · rw [swapped_other f h₁ h₂]
      exact hb z hz

theorem aboveBound_swap {f : Ranking A n} {x y p : A} {t : ℕ}
    (h : Inversion f x y) (hb : AboveBound f p t) :
    AboveBound (swapRanks f x y) p t := by
  intro z hz
  by_cases h₁ : z=x
  · subst z
    rw [swapped_left]
    exact hb y (hz.trans h.1)
  · by_cases h₂ : z=y
    · subst z
      rw [swapped_right]
      exact (hb y hz).trans h.2.le
    · rw [swapped_other f h₁ h₂]
      exact hb z hz

/-- Maximal gap ensures the rank moved upward is now at least every
rank strictly below it. -/
theorem belowBound_of_best {f : Ranking A n} {x y : A} (h : BestInversion f x y) :
    BelowBound (swapRanks f x y) y (value f x) := by
  intro z hz
  by_cases he : z=x
  · subst z
    rw [swapped_left]
    exact h.1.2.le
  · rw [swapped_other f he hz.ne]
    by_contra! hl
    have hh := h.2 z y ⟨hz,h.1.2.trans hl⟩
    have hg : value f y < value f x := h.1.2
    omega

/-- Maximal gap also ensures the dual bound on a rank moved downward. -/
theorem aboveBound_of_best {f : Ranking A n} {x y : A} (h : BestInversion f x y) :
    AboveBound (swapRanks f x y) x (value f y) := by
  intro z hz
  by_cases he : z=y
  · subst z
    rw [swapped_right]
    exact h.1.2.le
  · rw [swapped_other f (ne_of_gt hz) he]
    by_contra! hl
    have hh := h.2 x z ⟨hz,hl.trans h.1.2⟩
    have hg : value f y < value f x := h.1.2
    omega

/-- Each rank is either at its initial position or has moved in one
direction and carries the barrier that rules out a later reversal. -/
def HasBarrier (initial f : Ranking A n) : Prop :=
  ∀ a : A, let b := f.symm (initial a)
    b=a ∨ (a≤b ∧ BelowBound f b (value initial a)) ∨
      (b≤a ∧ AboveBound f b (value initial a))

theorem initial_barrier (f : Ranking A n) : HasBarrier f f := by
  intro a
  exact Or.inl (f.symm_apply_apply a)

theorem position_swapped (initial f : Ranking A n) (x y a : A) :
    (swapRanks f x y).symm (initial a)=Equiv.swap x y (f.symm (initial a)) := by
  rfl

theorem barrier_after_best {initial f : Ranking A n} {x y : A}
    (hf : HasBarrier initial f) (h : BestInversion f x y) :
    HasBarrier initial (swapRanks f x y) := by
  intro a
  let b := f.symm (initial a)
  have hval : value f b = value initial a := by simp [b,value]
  have hb := hf a
  change b=a ∨ (a≤b ∧ BelowBound f b (value initial a)) ∨
    (b≤a ∧ AboveBound f b (value initial a)) at hb
  change (swapRanks f x y).symm (initial a)=a ∨
    (a≤(swapRanks f x y).symm (initial a) ∧ BelowBound (swapRanks f x y)
      ((swapRanks f x y).symm (initial a)) (value initial a)) ∨
    ((swapRanks f x y).symm (initial a)≤a ∧ AboveBound (swapRanks f x y)
      ((swapRanks f x y).symm (initial a)) (value initial a))
  rw [position_swapped]
  change Equiv.swap x y b=a ∨ (a≤Equiv.swap x y b ∧ BelowBound (swapRanks f x y)
    (Equiv.swap x y b) (value initial a)) ∨
    (Equiv.swap x y b≤a ∧ AboveBound (swapRanks f x y) (Equiv.swap x y b) (value initial a))
  by_cases hbx : b=x
  · rw [hbx,Equiv.swap_apply_left]
    rw [hbx] at hval hb
    refine Or.inr (Or.inl ⟨?_,?_⟩)
    · rcases hb with h0 | ⟨hu,_⟩ | ⟨_,hd⟩
      · exact h0.symm.le.trans h.1.1.le
      · exact hu.trans h.1.1.le
      · have he := hd y h.1.1
        rw [← hval] at he
        exact (not_le_of_gt h.1.2 he).elim
    · rw [← hval]
      exact belowBound_of_best h
  · by_cases hby : b=y
    · rw [hby,Equiv.swap_apply_right]
      rw [hby] at hval hb
      refine Or.inr (Or.inr ⟨?_,?_⟩)
      · rcases hb with h0 | ⟨_,hu⟩ | ⟨hd,_⟩
        · exact h.1.1.le.trans h0.le
        · have he := hu x h.1.1
          rw [← hval] at he
          exact (not_le_of_gt h.1.2 he).elim
        · exact h.1.1.le.trans hd
      · rw [← hval]
        exact aboveBound_of_best h
    · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
      rcases hb with h0 | ⟨ha,hu⟩ | ⟨ha,hd⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨ha,belowBound_swap h.1 hu⟩)
      · exact Or.inr (Or.inr ⟨ha,aboveBound_swap h.1 hd⟩)

#print axioms barrier_after_best

end ComparableSorting
