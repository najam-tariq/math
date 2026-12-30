import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach

namespace FeigenbaumTangency

open Filter Set
open scoped Topology ENNReal NNReal

theorem power_bound_of_complex_resolvent {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r < q)
    (hR : ∀ z : ℂ, r < ‖z‖ → z ∈ resolventSet ℂ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * q ^ n := by
  have hq : 0 < q := hr.trans_lt hrq
  have hrad : spectralRadius ℂ T ≤ ENNReal.ofReal r := by
    unfold spectralRadius
    refine iSup₂_le fun z hz => ?_
    have hzr : ‖z‖ ≤ r := le_of_not_gt fun h => hz (hR z h)
    calc
      (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hzr
  have hlt : spectralRadius ℂ T < ENNReal.ofReal q :=
    hrad.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hq).2 hrq)
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
    (gt_mem_nhds hlt)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  have hLarge (n : ℕ) (hn : N+1 ≤ n) : ‖T ^ n‖ ≤ q ^ n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h := (ENNReal.ofReal_lt_ofReal_iff hq).1 (hN n (by omega))
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h.le hn'.le
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn'.ne', Real.rpow_one,
      Real.rpow_natCast] at hp
    exact hp
  let S := ∑ j ∈ Finset.range (N+1), ‖T ^ j‖ / q ^ j
  have hpos (j : ℕ) : 0 ≤ ‖T ^ j‖ / q ^ j :=
    div_nonneg (norm_nonneg _) (pow_nonneg hq.le _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hpos j)
  refine ⟨1+S, by linarith, fun n => ?_⟩
  by_cases hn : N+1 ≤ n
  · calc
      ‖T ^ n‖ ≤ q ^ n := hLarge n hn
      _ ≤ (1+S)*q^n := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 1+S by linarith) (pow_nonneg hq.le n)
  · have hle : ‖T ^ n‖ / q ^ n ≤ S :=
      Finset.single_le_sum (f := fun j => ‖T ^ j‖ / q ^ j)
        (fun j _ => hpos j) (Finset.mem_range.2 (by omega))
    exact (div_le_iff₀ (pow_pos hq n)).1 (hle.trans (by linarith))

#print axioms power_bound_of_complex_resolvent
end FeigenbaumTangency
