import NT.NetworkScience.DeletionOrdering.PositiveGaps
import NT.NetworkScience.DeletionOrdering.MovingInternalDegree

open Set Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing
open Match SubsetSample

set_option maxHeartbeats 1500000 in
theorem moving_empirical_margin (plus : Bool)
    (size : ℕ → ℕ) (M : ℕ → Counts)
    [∀ n, Nonempty (Full (stubColor (n := size n+1)) (M n))]
    (hsize : Tendsto (fun n => ((size n+1:ℕ):ℝ)) atTop atTop)
    (hK : Tendsto (fun n => (M n (superType plus) (superType plus):ℝ)/((size n+1:ℕ):ℝ))
      atTop (𝓝 (diagonalRate plus (superType plus):ℝ))) :
    Tendsto (fun n : ℕ =>
      FiniteAverage.mean (fun p : Full (stubColor (n := size n+1)) (M n) =>
        if empiricalScore plus (size n+1) p ≤ limitScore plus/2 then 1 else 0)) atTop (𝓝 0) := by
  classical
  let i := superType plus
  let d := degree i
  let s := (superRetention plus:ℝ)
  let g := fun k => binomialMass d k (internalParameter plus i)
  let J := Finset.range (d+1)
  let C := ∑ k∈J, |scoreTerm s k|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hg : 0<criticalScore d s g := binomialScore_pos plus
  let δ := criticalScore d s g / (2*(C+1))
  have hδ : 0<δ := div_pos hg (by linarith)
  have hdC : δ*C<criticalScore d s g-limitScore plus/2 := by
    change δ*C<criticalScore d s g-criticalScore d s g/2
    have hc : (2*(C+1):ℝ)>0 := by linarith
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hc).2
    have he := mul_lt_mul_of_pos_left (show C<C+1 by linarith) hg
    nlinarith only [he]
  let f (n : ℕ) (p : Full (stubColor (n := size n+1)) (M n)) (k : ℕ) :=
    FiniteAverage.mean (fun v : TypeVertices (size n+1) i => degreeIndicator k p v)
  have hl (k : ℕ) : Tendsto
      (fun n => FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0))
      atTop (𝓝 0) := moving_empirical_internal_degree plus i k size M hsize hK hδ
  have hsum : Tendsto
      (fun n => ∑ k∈J, FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum J (fun k _ => hl k)
  apply squeeze_zero (fun n => div_nonneg
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)) _ hsum
  intro n
  change FiniteAverage.mean (fun p => if criticalScore d s (f n p) ≤ limitScore plus/2 then (1:ℝ) else 0) ≤ _
  rw [← show FiniteAverage.mean (fun p => ∑ k∈J, if δ ≤ |f n p k-g k| then (1:ℝ) else 0) =
      ∑ k∈J, FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0) by
    unfold FiniteAverage.mean
    rw [← Finset.sum_div,Finset.sum_comm]]
  apply FiniteAverage.mean_le
  intro p
  split_ifs with hb
  · have hex : ∃ k∈J, δ ≤ |f n p k-g k| := by
      by_contra! hn
      exact hb.not_gt (score_gt_of_close hdC (fun k hk => (hn k hk).le))
    obtain ⟨k,hk,h⟩ := hex
    have hs := Finset.single_le_sum (s := J)
      (f := fun k => if δ ≤ |f n p k-g k| then (1:ℝ) else 0)
      (fun j _ => by
        change 0 ≤ (if δ ≤ |f n p j-g j| then (1:ℝ) else 0)
        split_ifs <;> norm_num) hk
    simpa only [if_pos h] using hs
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

set_option maxHeartbeats 1500000 in
theorem moving_gap_failure (plus : Bool)
    (size : ℕ → ℕ) (M : ℕ → Counts)
    [∀ n, Nonempty (Full (stubColor (n := size n+1)) (M n))]
    (hsize : Tendsto (fun n => ((size n+1:ℕ):ℝ)) atTop atTop)
    (hK : Tendsto (fun n => (M n (superType plus) (superType plus):ℝ)/((size n+1:ℕ):ℝ))
      atTop (𝓝 (diagonalRate plus (superType plus):ℝ))) :
    Tendsto (fun n : ℕ => FiniteAverage.mean
      (fun p : Full (stubColor (n := size n+1)) (M n) =>
        Retention.average (fun v : Vertex (size n+1) => (positiveRetention plus v.1:ℝ)) ∅
          (stubGapFailure plus (size n+1) (internal p (superType plus))))) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => gapError plus/((size n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hsize).const_mul (gapError plus)
  have hl := (moving_empirical_margin plus size M hsize hK).add he
  rw [add_zero] at hl
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg ?_) (Nat.cast_nonneg _)) ?_ hl
  · intro p _
    unfold Retention.average
    apply Finset.sum_nonneg
    intro χ _
    apply mul_nonneg (Retention.weight_nonneg
      (fun v : Vertex (size n+1) => (positiveRetention plus v.1:ℝ)) ∅ χ
      (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2))
    unfold stubGapFailure
    split_ifs <;> norm_num
  · intro n
    change _ ≤ FiniteAverage.mean (scoreFailure plus (size n+1)) + gapError plus/((size n+1:ℕ):ℝ)
    rw [← FiniteAverage.mean_const (A := Full (stubColor (n := size n+1)) (M n))
      (gapError plus/((size n+1:ℕ):ℝ)),← FiniteAverage.mean_add]
    exact FiniteAverage.mean_le _ _ (fun p => conditional_gap_failure_bound plus (Nat.succ_pos (size n)) p)

#print axioms moving_gap_failure
end Pairing
end
end Newman
