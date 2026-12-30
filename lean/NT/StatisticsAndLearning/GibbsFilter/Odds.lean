import NT.StatisticsAndLearning.GibbsFilter.Future

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

def positiveData (z v : ℕ → Bool) : Observed where
  direct t θ := if z t = θ then 4/5 else 1/5
  direct_lo t θ := by split <;> norm_num
  direct_hi t θ := by split <;> norm_num
  sensor := v

def zeroData (v : ℕ → Bool) : Observed where
  direct _ θ := if θ then 1/5 else 1
  direct_lo t θ := by cases θ <;> norm_num
  direct_hi t θ := by cases θ <;> norm_num
  sensor := v

theorem marginalJoint_step_bounds (D : Observed) (t : ℕ) (θ : Bool) :
    (D.direct t θ*(9/20))*marginalJoint D t θ ≤ marginalJoint D (t+1) θ ∧
    marginalJoint D (t+1) θ ≤ (D.direct t θ*(11/20))*marginalJoint D t θ := by
  have hD : 0 ≤ D.direct t θ := by linarith [D.direct_lo t θ]
  have lo (x : Path t) (y : Bool) :
      pathJoint D t x θ*transProb t θ x y*(D.direct t θ*(9/20)) ≤ pathJoint D (t+1) (x,y) θ := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sensor_bounds y (D.sensor t)).1 hD)
      (mul_nonneg (pathJoint_pos D t x θ).le (by linarith [(trans_bounds t θ x y).1]))
  have hi (x : Path t) (y : Bool) :
      pathJoint D (t+1) (x,y) θ ≤ pathJoint D t x θ*transProb t θ x y*(D.direct t θ*(11/20)) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sensor_bounds y (D.sensor t)).2 hD)
      (mul_nonneg (pathJoint_pos D t x θ).le (by linarith [(trans_bounds t θ x y).1]))
  have hsum (c : ℝ) : (∑ x : Path t, ∑ y : Bool, pathJoint D t x θ*transProb t θ x y*c) =
      c*marginalJoint D t θ := by
    simp_rw [←sum_mul,←mul_sum,trans_sum,mul_one]
    rw [marginalJoint,sum_mul,mul_comm]
    rw [←sum_mul]
  have he : marginalJoint D (t+1) θ = ∑ x : Path t, ∑ y : Bool, pathJoint D (t+1) (x,y) θ :=
    Fintype.sum_prod_type _
  rw [he,←hsum,←hsum]
  exact ⟨sum_le_sum (fun x _ => sum_le_sum (fun y _ => lo x y)),
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => hi x y))⟩

def odds (D : Observed) (t : ℕ) : ℝ := marginalJoint D t true / marginalJoint D t false

theorem odds_pos (D : Observed) (t : ℕ) : 0<odds D t :=
  div_pos (marginalJoint_pos D t true) (marginalJoint_pos D t false)

theorem odds_zero (D : Observed) : odds D 0=1 := by
  have he : marginalJoint D 0 true=marginalJoint D 0 false := rfl
  unfold odds
  rw [he,div_self (marginalJoint_pos D 0 false).ne']

theorem odds_step_le (D : Observed) (t : ℕ)
    (h : D.direct t true*(11/20) ≤ D.direct t false*(9/20)) :
    odds D (t+1) ≤ odds D t := by
  have hl := (marginalJoint_step_bounds D t false).1
  have hu := (marginalJoint_step_bounds D t true).2
  have hF := marginalJoint_pos D t false
  have hT := marginalJoint_pos D t true
  have hFn := marginalJoint_pos D (t+1) false
  unfold odds
  rw [div_le_div_iff₀ hFn hF]
  calc
    _  ≤  (D.direct t true*(11/20))*marginalJoint D t true*marginalJoint D t false :=
      mul_le_mul_of_nonneg_right hu hF.le
    _  ≤  (D.direct t false*(9/20))*marginalJoint D t true*marginalJoint D t false :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hT.le) hF.le
    _ = marginalJoint D t true*((D.direct t false*(9/20))*marginalJoint D t false) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left hl hT.le

theorem post_false_eq (D : Observed) (t : ℕ) : post D t false=1/(1+odds D t) := by
  unfold post odds
  rw [evidence_marginal,Fintype.sum_bool]
  have h := marginalJoint_pos D t false
  have hT := marginalJoint_pos D t true
  field_simp [h.ne', (add_pos h hT).ne', (add_pos hT h).ne']
  ring

theorem post_true_eq (D : Observed) (t : ℕ) : post D t true=1-post D t false := by
  have h := post_sum D t
  rw [Fintype.sum_bool] at h
  linarith only [h]

theorem post_ratio_of_reading (D : Observed)
    (h : ∀ t, D.direct t true*(11/20) ≤ D.direct t false*(9/20))
    {s t : ℕ} (p : Segment s t) (θ : Bool) : post D t θ/post D s θ ≤ 2 := by
  have hO s : odds D (s+1) ≤ odds D s := odds_step_le D s (h s)
  have hM : Antitone (odds D) := antitone_nat_of_succ_le hO
  have hst : s ≤ t := by induction p with
    | empty => exact le_rfl
    | cons p ih => exact (Nat.le_succ _).trans ih
  have ht : 0<1+odds D t := by linarith [odds_pos D t]
  have hs : 0<1+odds D s := by linarith [odds_pos D s]
  have hs0 : odds D s ≤ 1 := by simpa only [odds_zero] using hM (Nat.zero_le s)
  cases θ
  · have hS : (1/2:ℝ) ≤ post D s false := by
      rw [post_false_eq,le_div_iff₀ hs]
      linarith
    rw [div_le_iff₀ (post_pos D s false)]
    linarith [post_le_one D t false]
  · have hA : post D s false ≤ post D t false := by
      rw [post_false_eq,post_false_eq]
      exact one_div_le_one_div_of_le ht (add_le_add_right (hM hst) 1)
    have hh : post D t true ≤ post D s true := by
      rw [post_true_eq,post_true_eq]
      linarith
    rw [div_le_iff₀ (post_pos D s true)]
    linarith [post_pos D s true]

theorem zeroData_ratios (v : ℕ → Bool) {s t : ℕ} (p : Segment s t) (θ : Bool) :
    post (zeroData v) t θ/post (zeroData v) s θ ≤ 2 :=
  post_ratio_of_reading _ (fun _ => by norm_num [zeroData]) p θ

theorem positive_allzero_ratios (v : ℕ → Bool) {s t : ℕ} (p : Segment s t) (θ : Bool) :
    post (positiveData (fun _ => false) v) t θ/post (positiveData (fun _ => false) v) s θ ≤ 2 :=
  post_ratio_of_reading _ (fun _ => by norm_num [positiveData]) p θ

def squaredOdds (D : Observed) (s t : ℕ) : ℝ :=
  ∑ θ : Bool, (post D t θ)^2/post D s θ

theorem squaredOdds_nonneg (D : Observed) (s t : ℕ) : 0  ≤  squaredOdds D s t :=
  sum_nonneg fun θ _ => div_nonneg (sq_nonneg _) (post_pos D s θ).le

end
end ParticleGibbs
