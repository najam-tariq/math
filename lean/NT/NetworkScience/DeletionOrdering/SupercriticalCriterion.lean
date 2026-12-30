import NT.NetworkScience.DeletionOrdering.SupercriticalInput
import NT.NetworkScience.DeletionOrdering.InternalGraph

open Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

open Match SubsetSample

def scoreTerm (s : ℝ) (k : ℕ) : ℝ := s*(k:ℝ)*((k:ℝ)-1)-(k:ℝ)

def criticalScore (d : ℕ) (s : ℝ) (f : ℕ→ℝ) : ℝ :=
  ∑ k∈Finset.range (d+1), scoreTerm s k*f k

lemma binomialScore_pos (plus : Bool) :
    0 < criticalScore (degree (superType plus)) (superRetention plus)
      (fun k => binomialMass (degree (superType plus)) k (internalParameter plus (superType plus))) := by
  let d := degree (superType plus)
  let t := internalParameter plus (superType plus)
  let s := (superRetention plus:ℝ)
  have hm := supercritical_moment_inputs plus
  change 0<binomialFirst d t ∧ 1<s*(binomialSecondFactorial d t / binomialFirst d t) at hm
  rw [← mul_div_assoc] at hm
  have hpos : 0<s*binomialSecondFactorial d t-binomialFirst d t := by
    have h := (lt_div_iff₀ hm.1).mp hm.2
    linarith
  refine hpos.trans_eq ?_
  unfold binomialFirst binomialSecondFactorial criticalScore
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by dsimp [scoreTerm,s,d,t]; ring)

lemma score_gt_of_close {d : ℕ} {s m : ℝ} {f g : ℕ→ℝ}
    {δ : ℝ}
    (hm : δ*(∑ k∈Finset.range (d+1), |scoreTerm s k|)<criticalScore d s g-m)
    (hf : ∀ k∈Finset.range (d+1), |f k-g k| ≤ δ) :
    m<criticalScore d s f := by
  have hh : |criticalScore d s f-criticalScore d s g| ≤
      δ*(∑ k∈Finset.range (d+1), |scoreTerm s k|) := by
    unfold criticalScore
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    calc
      _ ≤ ∑ k∈Finset.range (d+1), |scoreTerm s k*(f k-g k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hf k hk) (abs_nonneg _)
  have h₁ := (abs_le.mp hh).1
  linarith

def limitScore (plus : Bool) : ℝ :=
  criticalScore (degree (superType plus)) (superRetention plus)
    (fun k => binomialMass (degree (superType plus)) k (internalParameter plus (superType plus)))

def empiricalScore (plus : Bool) (n : ℕ) {M : Counts}
    (p : Full (stubColor (n := n)) M) : ℝ :=
  criticalScore (degree (superType plus)) (superRetention plus)
    (fun k => FiniteAverage.mean (fun v : TypeVertices n (superType plus) => degreeIndicator k p v))

/-- The empirical degree sequence of the supercritical internal
configuration model satisfies the strict site-percolation moment
criterion with probability tending to one. No giant-component
existence theorem is assumed here. -/
theorem empirical_supercritical_margin (plus : Bool) :
    Tendsto (fun n : ℕ =>
      FiniteAverage.mean (fun p : Full (stubColor (n := n+1)) (poolCounts plus (n+1)) =>
        if empiricalScore plus (n+1) p ≤ limitScore plus/2 then 1 else 0)) atTop (𝓝 0) := by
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
  let f (n : ℕ) (p : Full (stubColor (n := n+1)) (poolCounts plus (n+1))) (k : ℕ) :=
    FiniteAverage.mean (fun v : TypeVertices (n+1) i => degreeIndicator k p v)
  have hl (k : ℕ) : Tendsto
      (fun n => FiniteAverage.mean (fun p => if δ ≤ |f n p k-g k| then (1:ℝ) else 0))
      atTop (𝓝 0) := empirical_internal_degree plus i k hδ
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

theorem empirical_supercritical_criterion (plus : Bool) :
    Tendsto (fun n : ℕ =>
      FiniteAverage.mean (fun p : Full (stubColor (n := n+1)) (poolCounts plus (n+1)) =>
        if empiricalScore plus (n+1) p ≤ 0 then 1 else 0)) atTop (𝓝 0) := by
  have hm : 0 < limitScore plus := binomialScore_pos plus
  refine squeeze_zero (fun n => div_nonneg
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))
    ?_ (empirical_supercritical_margin plus)
  intro n
  apply FiniteAverage.mean_le
  intro p
  by_cases h : empiricalScore plus (n+1) p ≤ 0
  · have hh : empiricalScore plus (n+1) p ≤ limitScore plus/2 := h.trans (by linarith)
    rw [if_pos h,if_pos hh]
  · rw [if_neg h]
    split_ifs <;> norm_num

#print axioms empirical_supercritical_margin
#print axioms empirical_supercritical_criterion

end Pairing
end
end Newman
