/- Frozen reference for family 063. Keep separate from the candidate import graph. -/
import NT.Combinatorics.DickeyRosenberg.Uniqueness

namespace DickeyRosenberg
open scoped BigOperators

noncomputable def sourceTotal (T : Tree) (n : ℕ) : ℕ :=
  ∑ z ∈ Finset.range n, Nat.card (SourceHistory T z)

theorem sourceTotal_eq (T : Tree) (n : ℕ) : sourceTotal T n = total T n := by
  simp only [sourceTotal,total,historyCount_source]

/-- Both clauses of Conjecture 14 on a fixed leaf count. The two orientations
in the split express the source's unordered tree shape. -/
theorem conjecture14 (n : ℕ) (hn : 0<n) :
    (canonical n).size=n ∧
    (3≤n → ∃ t, PrintedPower n t ∧ 0<t ∧ t<n ∧
      (canonical n = Tree.fork (canonical t) (canonical (n-t)) ∨
       canonical n = Tree.fork (canonical (n-t)) (canonical t))) ∧
    (∀ T : Tree, T.size=n →
      sourceTotal T n ≤ sourceTotal (canonical n) n ∧
      (sourceTotal T n = sourceTotal (canonical n) n ↔ SameShape T (canonical n)) ∧
      ∀ z : ℕ, Nat.card (SourceHistory T z) ≤ Nat.card (SourceHistory (canonical n) z)) := by
  refine ⟨canonical_size hn,fun h => source_split h,?_⟩
  intro T hT
  subst n
  simp only [sourceTotal_eq]
  exact ⟨conjecture14_i_maximal T,conjecture14_i T,conjecture14_ii T⟩

#print axioms conjecture14
end DickeyRosenberg
