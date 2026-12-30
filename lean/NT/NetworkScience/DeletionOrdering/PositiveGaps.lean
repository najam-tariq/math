import NT.NetworkScience.DeletionOrdering.PositiveConditional
import NT.NetworkScience.DeletionOrdering.NewmanWeightedConcentration

open Finset Filter
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section
namespace Pairing
open Match

def positiveEta (plus : Bool) : ℝ := limitScore plus/300000

lemma positiveEta_pos (plus : Bool) : 0<positiveEta plus :=
  div_pos (binomialScore_pos plus) (by norm_num)

def stubGapFailure (plus : Bool) (n : ℕ) (S : Finset (Stub n)) (χ : Vertex n→Bool) : ℝ :=
  if OneType.explodedExcess (internalOwner S) χ < positiveEta plus*(S.card:ℝ) then 1 else 0

def scoreFailure (plus : Bool) (n : ℕ) {M : Counts}
    (p : Full (stubColor (n := n)) M) : ℝ :=
  if empiricalScore plus n p ≤ limitScore plus/2 then 1 else 0

def gapError (plus : Bool) : ℝ := 178000*5^4/(limitScore plus)^2

lemma gapError_nonneg (plus : Bool) : 0 ≤ gapError plus := by unfold gapError; positivity

lemma type_vertices_lower (i : Type3) (n : ℕ) : 3000*n ≤ vertices n i := by
  have hh : 3000 ≤ (![120000,55000,3000] : Type3→ℕ) i := by fin_cases i <;> decide
  rw [vertices,mul_comm 3000]
  exact Nat.mul_le_mul_left n hh

lemma internal_card_upper (plus : Bool) {n : ℕ} {M : Counts}
    (p : Full (stubColor (n := n)) M) :
    (internal p (superType plus)).card ≤ 300000*n := by
  rw [← stub_population_card]
  exact Finset.card_le_univ _

/-- The probability of losing the strict margin during independent
site deletion is bounded by the internal empirical error plus O(1/n).
The bound holds before conditioning on a particular internal pairing. -/
theorem conditional_gap_failure_bound (plus : Bool) {n : ℕ} {M : Counts} (hn : 0<n)
    (p : Full (stubColor (n := n)) M) :
    Retention.average (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅
      (stubGapFailure plus n (internal p (superType plus))) ≤ scoreFailure plus n p + gapError plus/(n:ℝ) := by
  let i := superType plus
  let S := internal p i
  let s (v : Vertex n) := (positiveRetention plus v.1:ℝ)
  let l := limitScore plus
  have hl : 0<l := binomialScore_pos plus
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  by_cases hbad : empiricalScore plus n p ≤ limitScore plus/2
  · simp only [scoreFailure,if_pos hbad]
    refine (Retention.average_mono s ∅ (fun v => (positiveRetention plus v.1).2.1)
      (fun v => (positiveRetention plus v.1).2.2) (g := fun _ => 1) ?_).trans ?_
    · intro χ
      unfold stubGapFailure
      split_ifs <;> norm_num
    · rw [Retention.average_const]
      exact le_add_of_nonneg_right (div_nonneg (gapError_nonneg _) hnR.le)
  · simp only [scoreFailure,if_neg hbad,zero_add]
    have hscore : l/2 < empiricalScore plus n p := lt_of_not_ge hbad
    have hex : (1500:ℝ)*l*n ≤ OneType.expectedExplodedExcess (internalOwner S) s := by
      rw [internal_expected_explosion]
      have hv : (3000:ℝ)*(n:ℝ) ≤ (vertices n i:ℝ) := by exact_mod_cast type_vertices_lower i n
      have ha := mul_le_mul_of_nonneg_right hv (show 0 ≤ l/2 by positivity)
      have hb := mul_le_mul_of_nonneg_left hscore.le (Nat.cast_nonneg (α := ℝ) (vertices n i))
      nlinarith only [ha,hb]
    have hgap : positiveEta plus*(S.card:ℝ) ≤ l*n := by
      have hc : (S.card:ℝ) ≤ 300000*(n:ℝ) := by exact_mod_cast internal_card_upper plus p
      have hh := mul_le_mul_of_nonneg_left hc hl.le
      change l/300000*(S.card:ℝ) ≤ l*n
      linarith only [hh]
    have hden : 0<l*(n:ℝ) := mul_pos hl hnR
    refine (Retention.average_mono s ∅ (fun v => (positiveRetention plus v.1).2.1)
      (fun v => (positiveRetention plus v.1).2.2)
      (g := fun χ => if l*n ≤ |OneType.explodedExcess (internalOwner S) χ -
        OneType.expectedExplodedExcess (internalOwner S) s| then 1 else 0) ?_).trans ?_
    · intro χ
      change (if OneType.explodedExcess (internalOwner S) χ <
        positiveEta plus*(S.card:ℝ) then (1:ℝ) else 0) ≤
        (if l*n ≤ |OneType.explodedExcess (internalOwner S) χ -
          OneType.expectedExplodedExcess (internalOwner S) s| then (1:ℝ) else 0)
      by_cases hg : OneType.explodedExcess (internalOwner S) χ < positiveEta plus*(S.card:ℝ)
      · have hh := hg.trans_le hgap
        have hab : l*n ≤ |OneType.explodedExcess (internalOwner S) χ -
            OneType.expectedExplodedExcess (internalOwner S) s| := by
          refine le_trans ?_ (neg_le_abs _)
          linear_combination hh.le + hex + 1498 * hden.le
        rw [if_pos hg,if_pos hab]
      · rw [if_neg hg]
        split_ifs <;> norm_num
    · refine (OneType.exploded_deviation_bound (internalOwner S) s 5
        (fun v => (positiveRetention plus v.1).2.1)
        (fun v => (positiveRetention plus v.1).2.2)
        (internal_degree_cap p i) hden).trans ?_
      rw [vertex_card,Nat.cast_mul]
      change _ ≤ (178000*5^4/l^2)/(n:ℝ)
      have hn₀ : (n:ℝ) ≠ 0 := hnR.ne'
      have hl₀ : l ≠ 0 := hl.ne'
      field_simp <;> ring_nf <;> norm_num

theorem gap_failure_tendsto (plus : Bool) :
    Tendsto (fun n : ℕ => FiniteAverage.mean
      (fun p : Full (stubColor (n := n+1)) (poolCounts plus (n+1)) =>
        Retention.average (fun v : Vertex (n+1) => (positiveRetention plus v.1:ℝ)) ∅
          (stubGapFailure plus (n+1) (internal p (superType plus))))) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => gapError plus/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hn).const_mul (gapError plus)
  have hl := (empirical_supercritical_margin plus).add he
  rw [add_zero] at hl
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg ?_) (Nat.cast_nonneg _)) ?_ hl
  · intro p _
    unfold Retention.average
    apply Finset.sum_nonneg
    intro χ _
    apply mul_nonneg (Retention.weight_nonneg
      (fun v : Vertex (n+1) => (positiveRetention plus v.1:ℝ)) ∅ χ
      (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2))
    unfold stubGapFailure
    split_ifs <;> norm_num
  · intro n
    change _ ≤ FiniteAverage.mean (scoreFailure plus (n+1)) + gapError plus/((n+1:ℕ):ℝ)
    rw [← FiniteAverage.mean_const (A := Full (stubColor (n := n+1)) (poolCounts plus (n+1)))
      (gapError plus/((n+1:ℕ):ℝ)),← FiniteAverage.mean_add]
    exact FiniteAverage.mean_le _ _ (fun p => conditional_gap_failure_bound plus (Nat.succ_pos n) p)

#print axioms conditional_gap_failure_bound
#print axioms gap_failure_tendsto

end Pairing
end
end Newman
