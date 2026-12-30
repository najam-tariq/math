import NT.NetworkScience.CascadeWindows.QueuePools
import Mathlib.Data.ENNReal.BigOperators

open Finset Set MeasureTheory
open scoped ENNReal BigOperators unitInterval

namespace Watts.GraphQueue

abbrev PoolRow (m r d : ℕ) := Fin (r+1) × Fin (d+1) × Fin (m+1) × Bool

def PoolRow.counts {m r d : ℕ} (a : PoolRow m r d) (i : Fin 3) : ℕ :=
  if i=0 then a.2.2.1.val else if i=1 then a.1.val else a.2.1.val

def answerSet (k : ℕ) (b : Bool) : Set ℝ :=
  if b then Iic (cut (k+1)) else Ioi (cut (k+1))

noncomputable def answerWeight (L : Law) (k : ℕ) (b : Bool) : ℝ :=
  if b then vulnerability L (k+1) else 1-vulnerability L (k+1)

theorem answerWeight_nonneg (L : Law) (k : ℕ) (b : Bool) :
    0 ≤ answerWeight L k b := by
  rcases vulnerability_bounds L (Nat.succ_pos k) with ⟨ha,hb⟩
  cases b <;> simp [answerWeight,ha,sub_nonneg.mpr hb]

theorem answerSet_measurable (k : ℕ) (b : Bool) : MeasurableSet (answerSet k b) := by
  cases b
  · exact measurableSet_Ioi
  · exact measurableSet_Iic

theorem thresholdMeasure_answerSet (L : Law) (k : ℕ) (b : Bool) :
    thresholdMeasure L (answerSet k b) = ENNReal.ofReal (answerWeight L k b) := by
  cases b
  · change thresholdMeasure L (Ioi (cut (k+1))) = _
    rw [← Set.compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      thresholdMeasure_vulnerability L (Nat.succ_pos k), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (vulnerability_bounds L (Nat.succ_pos k)).1]
    rfl
  · exact thresholdMeasure_vulnerability L (Nat.succ_pos k)

noncomputable def rowReward (K : ℕ) (s : ℝ) (j h k : ℕ) (b : Bool) : ℝ :=
  (s⁻¹)^j - if j=0 ∧ h=0 ∧ k≤K ∧ b=true then 1-s^k else 0

theorem rowReward_nonneg (K : ℕ) {s : ℝ} (hs : 0 ≤ s) (j h k : ℕ) (b : Bool) :
    0 ≤ rowReward K s j h k b := by
  unfold rowReward
  split
  next hg => rw [hg.1,pow_zero,sub_sub_cancel]; exact pow_nonneg hs _
  next => exact sub_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hs) _)

theorem sum_answer_reward (L : Law) (K : ℕ) (s : ℝ) (j h k : ℕ) :
    (∑ b : Bool, answerWeight L k b * rowReward K s j h k b) =
      (s⁻¹)^j -
        (if j=0 ∧ h=0 ∧ k≤K then vulnerability L (k+1)*(1-s^k) else 0) := by
  rw [Fintype.sum_bool]
  by_cases hz : j=0 ∧ h=0 ∧ k≤K <;> simp [rowReward,answerWeight,hz] <;> ring

theorem testedMass_toReal_zero {m k : ℕ} (p : I) (hk : m < k) :
    (testedMass p m k).toReal = 0 := by
  rw [testedMass_toReal,Nat.choose_eq_zero_of_lt hk]
  simp

theorem cappedDeficit_as_row_sum (L : Law) (K m : ℕ) (p : I) (s : ℝ) :
    (∑ k ∈ range (m+1), (testedMass p m k).toReal *
      (if k≤K then vulnerability L (k+1)*(1-s^k) else 0)) =
      cappedFreshDeficit L K m p s := by
  let f := fun k : ℕ => (testedMass p m k).toReal *
    (if k≤K then vulnerability L (k+1)*(1-s^k) else 0)
  let n := max K m
  have h₁ : (∑ k ∈ range (m+1), f k) = ∑ k ∈ range (n+1), f k := by
    apply sum_subset (range_mono (Nat.succ_le_succ (le_max_right K m)))
    intro k _ hk
    have he : m < k := by simpa using hk
    simp [f,testedMass_toReal_zero p he]
  have h₂ : (∑ k ∈ range (K+1), f k) = ∑ k ∈ range (n+1), f k := by
    apply sum_subset (range_mono (Nat.succ_le_succ (le_max_left K m)))
    intro k _ hk
    have he : ¬ k≤K := by simpa [Nat.lt_succ_iff] using hk
    simp [f,he]
  change (∑ k ∈ range (m+1), f k) = _
  rw [h₁,←h₂,cappedFreshDeficit]
  exact sum_congr rfl (fun k hk => by simp [f,Nat.le_of_lt_succ (mem_range.mp hk)])

theorem sum_fresh_reward (L : Law) (K m : ℕ) (p : I) (s : ℝ) (j h : ℕ) :
    (∑ k ∈ range (m+1), (testedMass p m k).toReal *
      ((s⁻¹)^j -
        (if j=0 ∧ h=0 ∧ k≤K then vulnerability L (k+1)*(1-s^k) else 0))) =
      (s⁻¹)^j-(if j=0 ∧ h=0 then cappedFreshDeficit L K m p s else 0) := by
  have hm : (∑ k ∈ range (m+1), (testedMass p m k).toReal) = 1 := by
    simpa using testedMass_power_sum p m 1
  simp only [mul_sub,sum_sub_distrib,←sum_mul,hm,one_mul]
  by_cases hz : j=0 ∧ h=0
  · simp only [hz,true_and,if_true]
    congr 1
    rw [← cappedDeficit_as_row_sum]
    apply sum_congr rfl
    intro k _
    by_cases hk : k ≤ K
    · rw [if_pos hk,if_pos hk]; ring
    · simp [hk]
  · have hrow (k : ℕ) : ¬(j=0 ∧ h=0 ∧ k≤K) := fun he => hz ⟨he.1,he.2.1⟩
    simp [hrow,hz]

/-- The exact real expectation of the scalar reward in a full row,
with the three independent binomial counts and one threshold answer. -/
theorem sum_poolRow_reward (L : Law) (K m r d : ℕ) (p : I) (s : ℝ) :
    (∑ a : PoolRow m r d, (testedMass p r a.1).toReal *
      ((testedMass p d a.2.1).toReal * ((testedMass p m a.2.2.1).toReal *
        (answerWeight L a.2.2.1 a.2.2.2 * rowReward K s a.1 a.2.1 a.2.2.1 a.2.2.2)))) =
      queueMultiplier L K m r (r+d) p s := by
  have hf (j h : ℕ) :
      (∑ k : Fin (m+1), (testedMass p m k).toReal *
        ((s⁻¹)^j - (if j=0 ∧ h=0 ∧ k.val≤K then vulnerability L (k.val+1)*(1-s^k.val) else 0))) =
        (s⁻¹)^j-(if j=0 ∧ h=0 then cappedFreshDeficit L K m p s else 0) :=
    (Fin.sum_univ_eq_sum_range (fun k => (testedMass p m k).toReal *
        ((s⁻¹)^j-(if j=0 ∧ h=0 ∧ k≤K then vulnerability L (k+1)*(1-s^k) else 0))) (m+1)).trans
      (sum_fresh_reward L K m p s j h)
  simp only [Fintype.sum_prod_type,←mul_sum,sum_answer_reward,hf]
  let f (j h : ℕ) := (testedMass p r j).toReal * (testedMass p d h).toReal *
    ((s⁻¹)^j-(if j=0 ∧ h=0 then cappedFreshDeficit L K m p s else 0))
  rw [queueMultiplier_eq_full_scan_average]
  change _ = ∑ j ∈ range (r+1), ∑ h ∈ range (d+1), f j h
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ h ∈ range (d+1), f j h) (r+1)]
  apply sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range (f j) (d+1),mul_sum]
  exact sum_congr rfl (fun h _ => by dsimp [f]; ring)

#print axioms sum_poolRow_reward

end Watts.GraphQueue
