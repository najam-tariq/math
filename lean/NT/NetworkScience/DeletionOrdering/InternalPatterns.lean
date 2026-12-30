import NT.NetworkScience.DeletionOrdering.InternalSet
import NT.NetworkScience.DeletionOrdering.HypergeometricLimit
import NT.NetworkScience.DeletionOrdering.MatchingFiniteError

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section

namespace SubsetSample

variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

def yesLabels (e : L ↪ A) (mask : L→Bool) : Finset A :=
  (Finset.univ.filter (fun l => mask l)).map e

def noLabels (e : L ↪ A) (mask : L→Bool) : Finset A :=
  (Finset.univ.filter (fun l => ¬mask l)).map e

def yesCount (mask : L→Bool) : ℕ := (Finset.univ.filter (fun l => mask l)).card
def noCount (mask : L→Bool) : ℕ := (Finset.univ.filter (fun l => ¬mask l)).card

@[simp] lemma yesLabels_card (e : L ↪ A) (mask : L→Bool) :
    (yesLabels e mask).card=yesCount mask := Finset.card_map _

@[simp] lemma noLabels_card (e : L ↪ A) (mask : L→Bool) :
    (noLabels e mask).card=noCount mask := Finset.card_map _

lemma labels_disjoint (e : L ↪ A) (mask : L→Bool) :
    Disjoint (yesLabels e mask) (noLabels e mask) := by
  apply Finset.disjoint_left.mpr
  intro a hp hq
  obtain ⟨l,hl,hla⟩ := Finset.mem_map.mp hp
  obtain ⟨r,hr,hra⟩ := Finset.mem_map.mp hq
  have h := e.injective (hla.trans hra.symm)
  subst r
  exact (Finset.mem_filter.mp hr).2 ((Finset.mem_filter.mp hl).2)

lemma agrees_labels (e : L ↪ A) (mask : L→Bool) (S : Finset A) :
    agrees (yesLabels e mask) (noLabels e mask) S ↔ ∀ l, e l∈S ↔ mask l := by
  constructor
  · intro h l
    constructor
    · intro hl
      by_contra hn
      exact Finset.disjoint_left.mp h.2
        (Finset.mem_map.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩) hl
    · intro hl
      exact h.1 (Finset.mem_map.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩)
  · intro h
    constructor
    · intro a ha
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp ha
      exact (h l).mpr (Finset.mem_filter.mp hl).2
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hl).2 ((h l).mp hb)

def subsetPatternProbability (e : L ↪ A) (mask : L→Bool) (k : ℕ) : ℝ :=
  (Fintype.card {S : Sized A k // agrees (yesLabels e mask) (noLabels e mask) S.1}:ℝ) /
    Fintype.card (Sized A k)

lemma subsetPatternProbability_eq_sum (e : L ↪ A) (mask : L→Bool) (k : ℕ) :
    subsetPatternProbability e mask k =
      (∑ S : Sized A k, if agrees (yesLabels e mask) (noLabels e mask) S.1 then (1:ℝ) else 0) /
        Fintype.card (Sized A k) := by
  unfold subsetPatternProbability
  have h := Fintype.card_subtype (α := Sized A k) (fun S => agrees (yesLabels e mask) (noLabels e mask) S.1)
  rw [h,Finset.sum_boole]

lemma subset_pattern_eq (e : L ↪ A) (mask : L→Bool) {k : ℕ} (hk : yesCount mask≤k) :
    subsetPatternProbability e mask k = patternRatio (Fintype.card A) k (yesCount mask) (noCount mask) := by
  unfold subsetPatternProbability patternRatio
  rw [pattern_count _ _ (labels_disjoint e mask) (by simpa using hk),sized_card,yesLabels_card,noLabels_card]

end SubsetSample

namespace Pairing

open SubsetSample Match

def diagonalRate (plus : Bool) (i : Type3) : ℕ := poolCounts plus 1 i i

lemma poolDiagonal_rate (plus : Bool) (n : ℕ) (i : Type3) :
    poolCounts plus n i i = diagonalRate plus i*n := by
  cases plus <;> simp [poolCounts,diagonalRate] <;> ring

lemma diagonalRate_pos (plus : Bool) (i : Type3) : 0<diagonalRate plus i := by
  cases plus <;> fin_cases i <;> decide

lemma diagonalRate_lt (plus : Bool) (i : Type3) : diagonalRate plus i<rowRate i := by
  cases plus <;> fin_cases i <;> decide

lemma stubRow_card (n : ℕ) (i : Type3) :
    Fintype.card (Row (stubColor (n := n)) i)=rowRate i*n := by
  have h := fullType_card n i
  unfold Match.History.allType at h
  rw [← Fintype.card_subtype] at h
  exact h

def internalPatternProbability {L : Type*} [Fintype L] [DecidableEq L]
    (plus : Bool) (n : ℕ) (i : Type3)
    (e : L ↪ Row (stubColor (n := n)) i) (mask : L→Bool) : ℝ :=
  (∑ p : Full (stubColor (n := n)) (poolCounts plus n),
    if agrees (yesLabels e mask) (noLabels e mask) (rowInternal p i) then 1 else 0) /
    Fintype.card (Full (stubColor (n := n)) (poolCounts plus n))

set_option maxHeartbeats 3000000 in
/-- The finite pattern probability in the actual matching ensemble is
the hypergeometric probability for its full internal stub row. -/
theorem matching_pattern_eq {L : Type*} [Fintype L] [DecidableEq L]
    (plus : Bool) (n : ℕ) (i : Type3)
    (e : L ↪ Row (stubColor (n := n)) i) (mask : L→Bool)
    (hk : yesCount mask≤diagonalRate plus i*n) :
    internalPatternProbability plus n i e mask =
      patternRatio (rowRate i*n) (diagonalRate plus i*n) (yesCount mask) (noCount mask) := by
  unfold internalPatternProbability
  have he := row_uniform_expectation (color := stubColor (n := n)) (M := poolCounts plus n) i
    (fun S => if agrees (yesLabels e mask) (noLabels e mask) S.1 then (1:ℝ) else 0)
  change _ = (∑ S : SizedRow (stubColor (n := n)) i (poolCounts plus n i i), _) / _ at he
  refine he.trans ?_
  refine (subsetPatternProbability_eq_sum e mask (poolCounts plus n i i)).symm.trans ?_
  rw [subset_pattern_eq _ _ (by rwa [poolDiagonal_rate]),stubRow_card,poolDiagonal_rate]

/-- Every fixed injection of labels, including labels from more than
one vertex, has a limiting independent Bernoulli membership mask. -/
theorem matching_pattern_tendsto {L : Type*} [Fintype L] [DecidableEq L]
    (plus : Bool) (i : Type3)
    (e : ∀ n : ℕ, L ↪ Row (stubColor (n := n+1)) i) (mask : L→Bool) :
    Tendsto (fun n => internalPatternProbability plus (n+1) i (e n) mask) atTop
      (𝓝 (((diagonalRate plus i:ℝ)/rowRate i)^yesCount mask*
        (1-(diagonalRate plus i:ℝ)/rowRate i)^noCount mask)) := by
  have h := (patternRatio_tendsto (rowRate i) (diagonalRate plus i) (yesCount mask) (noCount mask)
    (diagonalRate_pos plus i) (diagonalRate_lt plus i)).comp (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (yesCount mask)] with n hn
  have hp := diagonalRate_pos plus i
  have hkn : yesCount mask≤diagonalRate plus i*(n+1) :=
    (hn.trans (by omega : n≤n+1)).trans (by simpa using Nat.mul_le_mul_right (n+1) hp)
  exact (matching_pattern_eq plus (n+1) i (e n) mask hkn).symm

#print axioms matching_pattern_eq
#print axioms matching_pattern_tendsto

end Pairing

end
end Newman
