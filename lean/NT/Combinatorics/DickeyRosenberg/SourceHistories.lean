import NT.Combinatorics.DickeyRosenberg.Histories
import NT.Combinatorics.DickeyRosenberg.Moves
namespace DickeyRosenberg
open Set
noncomputable section

/-- The source's surjections from internal vertices to ordered event slots.
No quotient by automorphisms of the shape is taken. -/
def SourceHistory (T : Tree) (z : ℕ) :=
  { f : T.positions → eventSlots z //
    Function.Surjective f ∧ ∀ x y : T.positions, Descendant x.val y.val → (f x).val < (f y).val }

def toSource {T : Tree} {z : ℕ} (h : History T z) : SourceHistory T z :=
  ⟨eventMap h,eventMap_onto h,fun x _ hxy => (strict_ancestors h hxy x.property).2⟩

def ofSource {T : Tree} {z : ℕ} (h : SourceHistory T z) : History T z := by
  classical
  let f (p : Position) : ℕ := if hp : p∈T.positions then (h.val ⟨p,hp⟩).val else 0
  have fval (p : Position) (hp : p∈T.positions) : f p=(h.val ⟨p,hp⟩).val := by simp [f,hp]
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro p hp; simp [f,hp]
  · intro p hp
    rw [fval p hp]
    exact (h.val ⟨p,hp⟩).property.1
  · intro hp
    rw [fval [] hp]
    exact Nat.lt_succ_of_le (h.val ⟨[],hp⟩).property.2
  · intro bit p hb
    have hp := T.closed hb
    rw [fval _ hb,fval _ hp]
    exact h.property.2 ⟨_,hb⟩ ⟨_,hp⟩ (.child bit p)
  · ext j
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [fval p hp]
      exact (h.val ⟨p,hp⟩).property
    · intro hj
      obtain ⟨⟨p,hp⟩,he⟩ := h.property.1 ⟨j,hj⟩
      exact ⟨p,hp,(fval p hp).trans (congrArg Subtype.val he)⟩

def history_equiv_source (T : Tree) (z : ℕ) : History T z ≃ SourceHistory T z := by
  classical
  refine ⟨toSource,ofSource,?_,?_⟩
  · intro h
    apply Subtype.ext
    funext p
    by_cases hp : p∈T.positions
    · simp [ofSource,toSource,eventMap,hp]
    · simp [ofSource,hp,h.property.1.zero p hp]
  · intro h
    apply Subtype.ext
    funext p
    apply Subtype.ext
    simp [ofSource,toSource,eventMap,p.property]

theorem historyCount_source (T : Tree) (z : ℕ) :
    historyCount T z = Nat.card (SourceHistory T z) :=
  Nat.card_congr (history_equiv_source T z)

inductive SameShape : Tree → Tree → Prop
  | refl (A : Tree) : SameShape A A
  | swap (A B : Tree) : SameShape (A.fork B) (B.fork A)
  | fork {A B C D : Tree} : SameShape A C → SameShape B D → SameShape (A.fork B) (C.fork D)
  | symm {A B : Tree} : SameShape A B → SameShape B A
  | trans {A B C : Tree} : SameShape A B → SameShape B C → SameShape A C

theorem SameShape.counts {A B : Tree} (h : SameShape A B) : (A ≼ₕ B) ∧ (B ≼ₕ A) := by
  induction h with
  | refl A => exact ⟨dominates_refl A,dominates_refl A⟩
  | swap A B => exact ⟨fork_swap A B,fork_swap B A⟩
  | fork _ _ ha hb => exact ⟨dominates_fork ha.1 hb.1,dominates_fork ha.2 hb.2⟩
  | symm _ h => exact h.symm
  | trans _ _ hf hg => exact ⟨dominates_trans hf.1 hg.1,dominates_trans hg.2 hf.2⟩

theorem SameShape.size_eq {A B : Tree} (h : SameShape A B) : A.size=B.size := by
  induction h with
  | refl => rfl
  | swap => exact Nat.add_comm _ _
  | fork _ _ h₁ h₂ => simp only [Tree.size,h₁,h₂]
  | symm _ h => exact h.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end
end DickeyRosenberg
