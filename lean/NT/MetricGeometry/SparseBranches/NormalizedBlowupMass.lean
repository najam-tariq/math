import NT.MetricGeometry.SparseBranches.TowerDoubling

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SparseBranching
noncomputable section

/-- Cheeger's rescaling of the reference measure: the new unit
ball is the old open ball of radius r, and has measure one. -/
def normalizedBallLaw (p : TowerLimit) (r : ℝ) : Measure TowerLimit :=
  (limitLaw (Metric.ball p r))⁻¹ • limitLaw

lemma originalBallMass_ne_zero (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    limitLaw (Metric.ball p r)≠0 :=
  (limitLaw_open_ball_pos p hr).ne'

theorem normalizedBallLaw_ball_one (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    normalizedBallLaw p r (Metric.ball p r)=1 := by
  rw [normalizedBallLaw,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel (originalBallMass_ne_zero p hr) (measure_ne_top _ _)]

theorem normalizedBallLaw_finite (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    IsFiniteMeasure (normalizedBallLaw p r) := by
  refine ⟨?_⟩
  rw [normalizedBallLaw,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact (ENNReal.inv_ne_top.mpr (originalBallMass_ne_zero p hr)).lt_top

lemma limitLaw_ball_pow_doubling (p : TowerLimit) {r : ℝ} (hr : 0<r) (k : ℕ) :
    limitLaw (Metric.ball p ((2:ℝ)^k*r))≤(128:ℝ≥0∞)^k*limitLaw (Metric.ball p r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (2:ℝ),mul_assoc,pow_succ' (128:ℝ≥0∞),mul_assoc]
    exact (limitLaw_openBall_doubling p (by positivity)).trans (mul_le_mul_right ih _)

theorem normalizedBallLaw_bigBall_bound (p : TowerLimit) {r : ℝ} (hr : 0<r) (k : ℕ) :
    normalizedBallLaw p r (Metric.ball p ((2:ℝ)^k*r))≤(128:ℝ≥0∞)^k := by
  let a := limitLaw (Metric.ball p r)
  have hne : a≠0 := originalBallMass_ne_zero p hr
  have hfin : a≠∞ := measure_ne_top _ _
  rw [normalizedBallLaw,Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ a⁻¹*((128:ℝ≥0∞)^k*a) := mul_le_mul_right (limitLaw_ball_pow_doubling p hr k) _
    _ = _ := by rw [mul_left_comm,ENNReal.inv_mul_cancel hne hfin,mul_one]

theorem normalizedBallLaw_smallBall_bound (p : TowerLimit) {r : ℝ} (hr : 0<r) (k : ℕ) :
    ((128:ℝ≥0∞)^k)⁻¹≤normalizedBallLaw p r (Metric.ball p (r/(2:ℝ)^k)) := by
  let a := limitLaw (Metric.ball p r)
  let b := limitLaw (Metric.ball p (r/(2:ℝ)^k))
  let C : ℝ≥0∞ := (128:ℝ≥0∞)^k
  have hne : a≠0 := originalBallMass_ne_zero p hr
  have hfin : a≠∞ := measure_ne_top _ _
  have hC : C≠0 := pow_ne_zero _ (by norm_num)
  have hCt : C≠∞ := by unfold C; simp
  have h := limitLaw_ball_pow_doubling p (r:=r/(2:ℝ)^k) (by positivity) k
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^k≠0)] at h
  have hb : a≤C*b := h
  have hb' : C⁻¹*a≤b := by
    exact (mul_le_mul_right hb C⁻¹).trans_eq (ENNReal.inv_mul_cancel_left hC hCt)
  rw [normalizedBallLaw,Measure.smul_apply,smul_eq_mul]
  calc
    C⁻¹ = a⁻¹*(C⁻¹*a) := by rw [mul_left_comm,ENNReal.inv_mul_cancel hne hfin,mul_one]
    _ ≤ a⁻¹*b := mul_le_mul_right hb' _

#print axioms normalizedBallLaw_ball_one
#print axioms normalizedBallLaw_bigBall_bound
#print axioms normalizedBallLaw_smallBall_bound

end
end SparseBranching
