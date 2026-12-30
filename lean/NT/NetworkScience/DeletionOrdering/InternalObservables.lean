import NT.NetworkScience.DeletionOrdering.InternalPatterns
import NT.NetworkScience.DeletionOrdering.Retention

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace SubsetSample

variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

def readMask (e : L ↪ A) (S : Finset A) : L→Bool := fun l => decide (e l∈S)

lemma agrees_iff_readMask (e : L ↪ A) (mask : L→Bool) (S : Finset A) :
    agrees (yesLabels e mask) (noLabels e mask) S ↔ readMask e S=mask := by
  rw [agrees_labels]
  constructor
  · intro h
    funext l
    have h₁ := h l
    by_cases hs : e l∈S <;> cases hv : mask l <;> simp_all [readMask]
  · intro h l
    rw [← h]
    simp [readMask]

lemma yesCount_le (mask : L→Bool) : yesCount mask≤Fintype.card L := (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma bernoulliWeight_eq_powers (p : ℝ) (mask : L→Bool) :
    Retention.weight (fun _ : L => p) ∅ mask =
      p^yesCount mask*(1-p)^noCount mask := by
  unfold Retention.weight Retention.factor
  simp only [Finset.notMem_empty,if_false]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l => mask l)]
  congr 1
  · calc
      _ = ∏ l ∈ Finset.univ.filter (fun l : L => mask l), p :=
        Finset.prod_congr rfl (fun l hl => if_pos (Finset.mem_filter.mp hl).2)
      _ = _ := Finset.prod_const _
  · calc
      _ = ∏ l ∈ Finset.univ.filter (fun l : L => ¬mask l), (1-p) :=
        Finset.prod_congr rfl (fun l hl => if_neg (Finset.mem_filter.mp hl).2)
      _ = _ := Finset.prod_const _

def iidExpectation {L : Type*} [Fintype L] [DecidableEq L] (p : ℝ) (g : (L→Bool)→ℝ) : ℝ :=
  ∑ mask : L→Bool, Retention.weight (fun _ : L => p) ∅ mask*g mask

/-- For disjoint label blocks, the two iid mask observables factor. -/
theorem iidExpectation_sum_product {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : ℝ) (g : (L→Bool)→ℝ) (h : (R→Bool)→ℝ) :
    iidExpectation p (fun mask : L⊕R→Bool => g (mask ∘ Sum.inl)*h (mask ∘ Sum.inr)) =
      iidExpectation p g * iidExpectation p h := by
  unfold iidExpectation
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type' (fun (l : L→Bool) (r : R→Bool) =>
    (Retention.weight (fun _ : L => p) ∅ l*g l)*(Retention.weight (fun _ : R => p) ∅ r*h r))]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow L R Bool)
  intro mask
  unfold Retention.weight
  rw [Fintype.prod_sum_type]
  have h₁ : (∏ l, Retention.factor (fun _ : L⊕R => p) ∅ (Sum.inl l) (mask (Sum.inl l))) =
      ∏ l, Retention.factor (fun _ : L => p) ∅ l (mask (Sum.inl l)) := by
    simp only [Retention.factor,Finset.notMem_empty,if_false]
  have h₂ : (∏ r, Retention.factor (fun _ : L⊕R => p) ∅ (Sum.inr r) (mask (Sum.inr r))) =
      ∏ r, Retention.factor (fun _ : R => p) ∅ r (mask (Sum.inr r)) := by
    simp only [Retention.factor,Finset.notMem_empty,if_false]
  rw [h₁,h₂]
  let a := ∏ l, Retention.factor (fun _ : L => p) ∅ l (mask (Sum.inl l))
  let b := ∏ r, Retention.factor (fun _ : R => p) ∅ r (mask (Sum.inr r))
  change (a*b)*(g (mask ∘ Sum.inl)*h (mask ∘ Sum.inr)) =
    (a*g (mask ∘ Sum.inl))*(b*h (mask ∘ Sum.inr))
  ring

end SubsetSample

namespace Pairing
open Match SubsetSample

variable {L : Type*} [Fintype L] [DecidableEq L]

def matchingObservable {n : ℕ} (plus : Bool) (i : Type3)
    (e : L ↪ Row (stubColor (n := n)) i) (g : (L→Bool)→ℝ) : ℝ :=
  (∑ p : Full (stubColor (n := n)) (poolCounts plus n), g (readMask e (rowInternal p i))) /
    Fintype.card (Full (stubColor (n := n)) (poolCounts plus n))

lemma matchingObservable_eq_sum {n : ℕ} (plus : Bool) (i : Type3)
    (e : L ↪ Row (stubColor (n := n)) i) (g : (L→Bool)→ℝ) :
    matchingObservable plus i e g =
      ∑ mask, internalPatternProbability plus n i e mask * g mask := by
  unfold matchingObservable internalPatternProbability
  simp_rw [agrees_iff_readMask,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  symm
  simp [ite_mul]

theorem matchingObservable_tendsto (plus : Bool) (i : Type3)
    (e : ∀ n : ℕ, L ↪ Row (stubColor (n := n+1)) i) (g : (L→Bool)→ℝ) :
    Tendsto (fun n => matchingObservable plus i (e n) g) atTop
      (𝓝 (iidExpectation ((diagonalRate plus i:ℝ)/rowRate i) g)) := by
  simp only [matchingObservable_eq_sum,iidExpectation,bernoulliWeight_eq_powers]
  exact tendsto_finset_sum _ (fun mask _ => (matching_pattern_tendsto plus i e mask).mul_const (g mask))

/-- The exact hypergeometric formula depends only on the mask, not
the selected labels. -/
theorem matchingObservable_embedding_independent {n : ℕ} (plus : Bool) (i : Type3)
    (e f : L ↪ Row (stubColor (n := n)) i) (g : (L→Bool)→ℝ)
    (h : Fintype.card L ≤ diagonalRate plus i*n) :
    matchingObservable plus i e g=matchingObservable plus i f g := by
  simp only [matchingObservable_eq_sum]
  apply Finset.sum_congr rfl
  intro mask _
  have hm := (yesCount_le mask).trans h
  rw [matching_pattern_eq plus n i e mask hm,matching_pattern_eq plus n i f mask hm]

#print axioms matchingObservable_tendsto
#print axioms iidExpectation_sum_product

end Pairing
end
end Newman
