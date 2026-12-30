import NT.Optimization.InfiniteReflections.Geometry

namespace GaoHan

open Finset
open scoped BigOperators
noncomputable section

def recurrent (w : Word) : Prop := ∀ i n, ∃ m, n ≤ m ∧ w m=i

def expires (w : Word) (hw : recurrent w) (n : ℕ) (i : Slot) : ℕ :=
  Nat.find (hw i n)

theorem expires_spec {w : Word} (hw : recurrent w) (n : ℕ) (i : Slot) :
    n≤expires w hw n i ∧ w (expires w hw n i)=i :=
  Nat.find_spec (hw i n)

theorem before_expires {w : Word} (hw : recurrent w) {n m : ℕ} {i : Slot}
    (hn : n ≤ m) (hm : m < expires w hw n i) : w m ≠ i := by
  intro h
  exact (not_le_of_gt hm) (Nat.find_min' (hw i n) ⟨hn,h⟩)

theorem expires_now {w : Word} (hw : recurrent w) (n : ℕ) :
    expires w hw n (w n)=n :=
  le_antisymm (Nat.find_min' (hw (w n) n) ⟨le_refl n,rfl⟩)
    (expires_spec hw n _).1

theorem expires_later {w : Word} (hw : recurrent w) {n : ℕ} {i : Slot}
    (hi : i≠w n) : n<expires w hw n i := by
  refine lt_of_le_of_ne (expires_spec hw n i).1 ?_
  intro h
  exact hi ((expires_spec hw n i).2.symm.trans (congrArg w h).symm)

theorem tetra_stays {w : Word} (i : Slot) {n m : ℕ} (hn : n ≤ m)
    (h : ∀ k, n ≤ k → k < m → w k≠i) :
    tetra w m i=tetra w n i := by
  induction m generalizing n with
  | zero =>
    have hh : n=0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases he : n=m+1
    · subst n
      rfl
    · have hm : n ≤ m := by omega
      rw [tetra_retained w m (h m hm (by omega)).symm]
      exact ih hm (fun k h₀ h₁=>h k h₀ (by omega))

def departing (w : Word) (n : ℕ) : E := tetra w n (w n)

theorem at_expiration {w : Word} (hw : recurrent w) (n : ℕ) (i : Slot) :
    tetra w n i=departing w (expires w hw n i) := by
  have ht := expires_spec hw n i
  unfold departing
  rw [ht.2]
  exact (tetra_stays i ht.1 (fun k h₀ h₁=>before_expires hw h₀ h₁)).symm

theorem reflected_expires_after_next {w : Word} (hw : recurrent w) (hn : nonbacktracking w)
    (n : ℕ) : n+1 < expires w hw (n+1) (w n) :=
  expires_later hw (hn n).symm

theorem departed_not_present {w : Word} (hn : nonbacktracking w) (n : ℕ) :
    ∀ m, n < m → ∀ i, tetra w m i ≠ departing w n := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hn' i
    by_cases hi : i=w m
    · subst i
      exact newVertex_ne_earlier hn m n (by omega) (w n)
    · rw [tetra_retained w m hi]
      by_cases he : m=n
      · subst m
        exact fun h=>hi ((tetra_injective w n) h)
      · exact ih (by omega) i

theorem departing_injective {w : Word} (hn : nonbacktracking w) :
    Function.Injective (departing w) := by
  intro n m h
  rcases lt_trichotomy n m with he|rfl|he
  · exact (departed_not_present hn n m he (w m) h.symm).elim
  · rfl
  · exact (departed_not_present hn m n he (w n) h).elim

def anchored (p : Slot→E) : Option Slot→E
  | none => 0
  | some i => p i

def sourceCentroid (p : Slot→E) (i : Slot) : E :=
  (1/3:ℝ) • ∑ j∈univ.erase (some i), anchored p j

/-- In dimension three the ordinary reflection uses coefficient one. -/
def sourceReflect (p : Slot→E) (i : Slot) : E :=
  sourceCentroid p i + (sourceCentroid p i - p i)

theorem sourceReflect_eq (p : Slot→E) (i : Slot) :
    sourceReflect p i = reflectVertex p i := by
  have h : (∑ j∈univ.erase (some i),anchored p j)=(∑ j∈otherSlots i,p j) := by
    apply add_right_cancel (b:=p i)
    have h₀ := sum_erase_add univ (anchored p) (mem_univ (some i))
    have h₁ : (∑ r∈otherSlots i,p r) + p i = ∑ r,p r :=
      sum_erase_add univ p (mem_univ i)
    rw [show anchored p (some i) = p i from rfl] at h₀
    rw [h₀, h₁]
    simp [anchored, Fintype.sum_option,otherSlots]
  unfold sourceReflect sourceCentroid reflectVertex
  rw [h]
  module

/-- Verifies the strict version of the published direct reflection branch.
The rank called nextWorst here is the largest retained cost. The second
conjunct records that the next simplex is obtained by that update. -/
def StrictDirect (f : E→ℝ) (p q : Slot→E) (i : Slot) : Prop :=
  (∀ j : Slot, f 0 < f (p j)) ∧
  (∀ j : Slot, j≠i → f (p j) < f (p i)) ∧
  (∃ nextWorst : Slot, nextWorst≠i ∧
    (∀ j, j≠i → f (p j) ≤ f (p nextWorst)) ∧
    f 0 < f (sourceReflect p i) ∧ f (sourceReflect p i) < f (p nextWorst)) ∧
  q=Function.update p i (sourceReflect p i)

private theorem tetra_update_source (w : Word) (n : ℕ) :
    tetra w (n+1)=Function.update (tetra w n) (w n) (sourceReflect (tetra w n) (w n)) := by
  rw [sourceReflect_eq]
  funext i
  by_cases hi : i=w n
  · subst i
    simpa [newVertex] using tetra_move w n
  · rw [Function.update_of_ne hi,tetra_retained w n hi]

/-- If the cost at the departing vertex is a strictly decreasing function
of its expiration, every step really is the ordinary direct branch. -/
theorem strict_direct_every_step {w : Word} (hw : recurrent w) (hn : nonbacktracking w)
    (f : E→ℝ) (a : ℕ→ℝ) (ha : StrictAnti a) (hpos : ∀ n,0<a n)
    (h0 : f 0=0) (hcost : ∀ n, f (departing w n)=1+a n) :
    ∀ n, StrictDirect f (tetra w n) (tetra w (n+1)) (w n) := by
  intro n
  have hnow : f (tetra w n (w n))=1+a n := hcost n
  have hval (j : Slot) : f (tetra w n j)=1+a (expires w hw n j) := by
    rw [at_expiration hw,hcost]
  have hnew : f (sourceReflect (tetra w n) (w n))=1+a (expires w hw (n+1) (w n)) := by
    rw [sourceReflect_eq,←tetra_move w n,newVertex,at_expiration hw,hcost]
  refine ⟨?_,?_,?_, tetra_update_source _ _⟩
  · intro j
    rw [h0,hval]
    linarith [hpos (expires w hw n j)]
  · intro j hj
    rw [hval,hnow]
    have hh := ha (expires_later hw hj)
    linarith
  · let j := w (n+1)
    have hj : j≠w n := hn n
    have he : expires w hw n j=n+1 := by
      have hle : expires w hw n j≤n+1 := Nat.find_min' (hw j n) ⟨by omega,rfl⟩
      have hgt := expires_later hw hj
      omega
    refine ⟨j,hj,?_,?_,?_⟩
    · intro i hi
      rw [hval,hval,he]
      have hh : n+1 ≤ expires w hw n i := Nat.succ_le_of_lt (expires_later hw hi)
      exact add_le_add (le_refl 1) (ha.antitone hh)
    · rw [h0,hnew]
      linarith [hpos (expires w hw (n+1) (w n))]
    · rw [hnew,hval,he]
      linarith [ha (reflected_expires_after_next hw hn n)]

#print axioms sourceReflect_eq
#print axioms departing_injective
#print axioms strict_direct_every_step

end
end GaoHan
