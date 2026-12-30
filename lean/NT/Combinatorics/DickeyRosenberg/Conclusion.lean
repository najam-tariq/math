import NT.Combinatorics.DickeyRosenberg.Optimality
import NT.Combinatorics.DickeyRosenberg.SourceHistories

namespace DickeyRosenberg
open Set

/-- An integer characterization of the singled-out power of two in Theorem 7:
t/2 ≤ (n−1)/3 < t. It also applies when n=3 and the logarithm is negative. -/
def PrintedPower (n t : ℕ) : Prop :=
  (∃ k : ℕ, t=2^k) ∧ 3*t ≤ 2*(n-1) ∧ 2*(n-1) < 6*t

theorem printedPower_unique {n s t : ℕ} (hs : PrintedPower n s) (ht : PrintedPower n t) : s=t := by
  rcases hs with ⟨⟨i,rfl⟩,hL,hU⟩
  rcases ht with ⟨⟨j,rfl⟩,hL',hU'⟩
  rcases lt_trichotomy i j with hj | h | hi
  · have hP : (2:ℕ)^(i+1)≤2^j := Nat.pow_le_pow_right (by decide) hj
    rw [pow_succ] at hP
    omega
  · rw [h]
  · have hP : (2:ℕ)^(j+1)≤2^i := Nat.pow_le_pow_right (by decide) hi
    rw [pow_succ] at hP
    omega

theorem source_split {n : ℕ} (hn : 3≤n) :
    ∃ t, PrintedPower n t ∧ 0<t ∧ t<n ∧
      (canonical n = Tree.fork (canonical t) (canonical (n-t)) ∨
       canonical n = Tree.fork (canonical (n-t)) (canonical t)) := by
  let h := Nat.log2 n - 1
  let a : ℕ := 2^h
  have hLog : h+1=Nat.log2 n := by
    have h₁ : 1≤Nat.log2 n := (Nat.le_log2 (by omega : n≠0)).mpr (by omega : 2^1≤n)
    unfold h; omega
  have hA : 2*a≤n := by
    have hc := Nat.log2_self_le (by omega : n≠0)
    rw [←hLog,pow_succ] at hc
    change 2*2^h≤n
    omega
  have hN : n≤4*a := by
    have hB := Nat.lt_log2_self (n := n)
    rw [←hLog,pow_succ,pow_succ] at hB
    change n≤4*2^h
    omega
  have ha : 0<a := pow_pos (by decide) _
  have hc : canonical n = Tree.fork (canonical (a+min (n-2*a) a))
      (canonical (a+(n-2*a-a))) := canonical_fork_layer hA hN
  by_cases hi : n≤3*a
  · refine ⟨a,⟨⟨h,rfl⟩,?_,by omega⟩,ha,by omega,Or.inr ?_⟩
    · by_cases ha1 : a=1
      · omega
      · omega
    · rw [hc]
      have he : a+min (n-2*a) a=n-a := by omega
      have he' : a+(n-2*a-a)=a := by omega
      rw [he,he']
  · refine ⟨2*a,⟨⟨h+1,by change 2*a=2^(h+1); rw [pow_succ]; unfold a; omega⟩,
      by omega,by omega⟩,by omega,by omega,Or.inl ?_⟩
    rw [hc]
    have he : a+min (n-2*a) a=2*a := by omega
    have he' : a+(n-2*a-a)=n-2*a := by omega
    rw [he,he']

/-- Conjecture 14(ii), for all z, hence in particular for every admissible z. -/
theorem conjecture14_ii (T : Tree) (z : ℕ) :
    Nat.card (SourceHistory T z) ≤ Nat.card (SourceHistory (canonical T.size) z) := by
  rw [←historyCount_source,←historyCount_source]
  exact historyCount_le (canonical_dominates T) z

/-- The history count with all event counts summed is maximal. -/
theorem conjecture14_i_maximal (T : Tree) :
    total T T.size ≤ total (canonical T.size) T.size :=
  total_le (canonical_dominates T) T.size

/-- Theorem 7 supplies precisely this strict count at the no-ties endpoint,
using our same leaf-labeled history count. No such strictness is required in
part (ii). -/
def SourceTheorem7 (T : Tree) : Prop :=
  ¬ SameShape T (canonical T.size) →
    Nat.card (SourceHistory T T.internal) <
      Nat.card (SourceHistory (canonical T.size) T.internal)

/-- Conjecture 14(i)'s uniqueness follows from the original paper's no-ties
Theorem 7. The dependency is an explicit hypothesis of this theorem. -/
theorem conjecture14_i_unique (T : Tree) (h₇ : SourceTheorem7 T) :
    total T T.size = total (canonical T.size) T.size ↔ SameShape T (canonical T.size) := by
  constructor
  · intro he
    by_contra! hn
    have hZ := h₇ hn
    rw [←historyCount_source,←historyCount_source] at hZ
    have hlt : T.internal<T.size := by rw [T.size_eq_internal]; omega
    have ht := total_strict (canonical_dominates T) hlt hZ
    exact ht.ne he
  · intro hs
    exact le_antisymm (total_le hs.counts.1 _) (total_le hs.counts.2 _)

#print axioms source_split
#print axioms conjecture14_ii
#print axioms conjecture14_i_maximal
#print axioms conjecture14_i_unique
end DickeyRosenberg
