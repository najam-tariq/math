import NT.RandomGraphs.Analyticity.Bounds
import NT.RandomGraphs.Analyticity.Model
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem row_norm_le (a b : ℝ) : ‖row a b‖ ≤ |a|+|b| := by
  unfold row
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

theorem bridge_root_pos (i : ℕ) : 0<Real.sqrt (bridge i) := Real.sqrt_pos.2 (bridge_pos i)
theorem bridge_root_le_one (i : ℕ) : Real.sqrt (bridge i)≤1 :=
  (Real.sqrt_le_iff).2 ⟨zero_le_one,by linarith [bridge_small i]⟩

def feedbackC (p : ℝ × ℝ) : ℝ := ∑' i,feedback i*rc (bridge i) p
def feedbackU (p : ℝ × ℝ) : ℝ := ∑' i,feedback i*ru (bridge i) p

theorem feedbackC_summable {p : ℝ × ℝ} (hp : p∈domain) :
    Summable (fun i => feedback i*rc (bridge i) p) := by
  have hN (i : ℕ) : 0≤feedback i*rc (bridge i) p :=
    mul_nonneg (feedback_pos i).le (leaf_first_bounds (bridge_pos i) (bridge_small i) hp).1
  have hB (i : ℕ) : feedback i*rc (bridge i) p≤feedback i*6 :=
    mul_le_mul_of_nonneg_left (leaf_first_bounds (bridge_pos i) (bridge_small i) hp).2.1
      (feedback_pos i).le
  exact Summable.of_nonneg_of_le hN hB (feedback_summable.mul_right 6)

theorem feedbackU_summable {p : ℝ × ℝ} (hp : p∈domain) :
    Summable (fun i => feedback i*ru (bridge i) p) := by
  have hN (i : ℕ) : 0≤feedback i*ru (bridge i) p :=
    mul_nonneg (feedback_pos i).le (leaf_first_bounds (bridge_pos i) (bridge_small i) hp).2.2.1
  have hB (i : ℕ) : feedback i*ru (bridge i) p≤feedback i*3 := by
    apply mul_le_mul_of_nonneg_left _ (feedback_pos i).le
    linarith [(leaf_first_bounds (bridge_pos i) (bridge_small i) hp).2.2.2, bridge_root_le_one i]
  exact Summable.of_nonneg_of_le hN hB (feedback_summable.mul_right 3)

theorem feedbackU_bounds {p : ℝ × ℝ} (hp : p∈domain) :
    0≤feedbackU p ∧ feedbackU p ≤ 3/256 := by
  constructor
  · exact tsum_nonneg fun i => mul_nonneg (feedback_pos i).le
      (leaf_first_bounds (bridge_pos i) (bridge_small i) hp).2.2.1
  · have h := (feedbackU_summable hp).tsum_le_tsum
      (g := fun i => feedback i * 3) (fun i => mul_le_mul_of_nonneg_left
        (by linarith [(leaf_first_bounds (bridge_pos i) (bridge_small i) hp).2.2.2,bridge_root_le_one i])
        (feedback_pos i).le) (feedback_summable.mul_right 3)
    rw [tsum_mul_right] at h
    unfold feedbackU
    linarith only [h,feedback_sum_bdd]

theorem tsum_smul_row (a x y : ℕ → ℝ)
    (hx : Summable fun i => a i*x i) (hy : Summable fun i => a i*y i) :
    (∑' i, a i • row (x i) (y i)) =
      row (∑' i,a i*x i) (∑' i,a i*y i) := by
  have h (i : ℕ) : a i • row (x i) (y i) =
      (a i*x i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (a i*y i) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp [row,smul_add,smul_smul]
  simp_rw [h]
  rw [Summable.tsum_add (hx.smul_const _) (hy.smul_const _),
    hx.tsum_smul_const,hy.tsum_smul_const,row]

theorem feedback_hasFDerivAt {p : ℝ × ℝ} (hp : p∈domain) :
    HasFDerivAt leafFeedback (row (feedbackC p) (feedbackU p)) p := by
  have h0 : Summable (fun i => feedback i*leafRoot (bridge i) p) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (feedback_pos i).le
      (leaf_spec (bridge_pos i) (bridge_small i) hp).1.1.le) ?_ feedback_summable
    intro i
    apply mul_le_of_le_one_right (feedback_pos i).le
    exact (leaf_spec (bridge_pos i) (bridge_small i) hp).1.2.le.trans (by norm_num)
  have h := hasFDerivAt_tsum_of_isPreconnected
    (s := domain) (x₀ := p) (x := p)
    (f := fun i q => feedback i*leafRoot (bridge i) q)
    (f' := fun i q => feedback i • row (rc (bridge i) q) (ru (bridge i) q))
    (feedback_summable.mul_right 9) domain_open domain_convex.isPreconnected
    (fun i q hq => (leaf_hasFDerivAt (bridge_pos i) (bridge_small i) hq).const_mul (feedback i))
    ?_ hp h0 hp
  · rw [tsum_smul_row _ _ _ (feedbackC_summable hp) (feedbackU_summable hp)] at h
    exact h
  · intro i q hq
    obtain ⟨hC0,hC,hU0,hU⟩ := leaf_first_bounds (bridge_pos i) (bridge_small i) hq
    rw [norm_smul,Real.norm_of_nonneg (feedback_pos i).le]
    apply mul_le_mul_of_nonneg_left _ (feedback_pos i).le
    have hh := row_norm_le (rc (bridge i) q) (ru (bridge i) q)
    rw [abs_of_nonneg hC0,abs_of_nonneg hU0] at hh
    linarith [bridge_root_le_one i]

def feedbackDC (p : ℝ × ℝ) : Row := ∑' i, feedback i • row (rcc (bridge i) p) (rcu (bridge i) p)
def feedbackDU (p : ℝ × ℝ) : Row := ∑' i, feedback i • row (rcu (bridge i) p) (ruu (bridge i) p)

theorem feedback_parts_deriv {p : ℝ × ℝ} (hp : p∈domain) :
    HasFDerivAt feedbackC (feedbackDC p) p ∧ HasFDerivAt feedbackU (feedbackDU p) p := by
  have hs₁ : Summable (fun i => feedback i * (464 / Real.sqrt (bridge i))) := by
    convert feedback_div_root_summable.mul_left (464:ℝ) using 1
    funext i
    ring
  have hs₂ : Summable (fun i => feedback i * 224) := feedback_summable.mul_right 224
  constructor
  · unfold feedbackC feedbackDC
    refine hasFDerivAt_tsum_of_isPreconnected
      (s := domain) (x₀ := p) (x := p) (f := fun i q => feedback i*rc (bridge i) q)
      (f' := fun i q => feedback i • row (rcc (bridge i) q) (rcu (bridge i) q))
      hs₁ domain_open domain_convex.isPreconnected
      (fun i q hq => (rc_hasFDerivAt (bridge_pos i) (bridge_small i) hq).const_mul (feedback i))
      ?_ hp (feedbackC_summable hp) hp
    intro i q hq
    rw [norm_smul,Real.norm_of_nonneg (feedback_pos i).le]
    apply mul_le_mul_of_nonneg_left _ (feedback_pos i).le
    have h1 := row_norm_le (rcc (bridge i) q) (rcu (bridge i) q)
    obtain ⟨ha,hb,_⟩ := leaf_second_bounds (bridge_pos i) (bridge_small i) hq
    have h2 : (152:ℝ)≤152/Real.sqrt (bridge i) := by
      rw [le_div_iff₀ (bridge_root_pos i)]
      linarith [bridge_root_le_one i]
    calc
      _ ≤ 312 / Real.sqrt (bridge i) + 152 / Real.sqrt (bridge i) :=
        h1.trans (add_le_add ha (hb.trans h2))
      _ = _ := by rw [← add_div]; norm_num
  · unfold feedbackU feedbackDU
    refine hasFDerivAt_tsum_of_isPreconnected
      (s := domain) (x₀ := p) (x := p) (f := fun i q => feedback i*ru (bridge i) q)
      (f' := fun i q => feedback i • row (rcu (bridge i) q) (ruu (bridge i) q))
      hs₂ domain_open domain_convex.isPreconnected
      (fun i q hq => (ru_hasFDerivAt (bridge_pos i) (bridge_small i) hq).const_mul (feedback i))
      ?_ hp (feedbackU_summable hp) hp
    intro i q hq
    rw [norm_smul,Real.norm_of_nonneg (feedback_pos i).le]
    apply mul_le_mul_of_nonneg_left _ (feedback_pos i).le
    have h1 := row_norm_le (rcu (bridge i) q) (ruu (bridge i) q)
    obtain ⟨_,ha,hb⟩ := leaf_second_bounds (bridge_pos i) (bridge_small i) hq
    linarith [bridge_root_le_one i]

theorem leaf_curvature_continuous {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) :
    ContinuousAt (rcc b) p ∧ ContinuousAt (rcu b) p ∧ ContinuousAt (ruu b) p := by
  have hR : ContinuousAt (leafRoot b) p :=
    (leafRoot_smooth hb hb' hp (n := 1) (by norm_num)).continuousAt
  have hrc : ContinuousAt (rc b) p := (rc_hasFDerivAt hb hb' hp).continuousAt
  have hru : ContinuousAt (ru b) p := (ru_hasFDerivAt hb hb' hp).continuousAt
  have hD : ContinuousAt (slope b) p := (slope_hasFDerivAt hb hb' hp).continuousAt
  have hD0 : slope b p≠0 := (leaf_slope hb hb' hp).1.ne'
  have hR1 : 1-leafRoot b p≠0 := by linarith [(leaf_spec hb hb' hp).1.2]
  have hh : ContinuousAt (fun q => hazard₂ (leafRoot b q)) p := by
    unfold hazard₂
    exact ((continuousAt_const.sub hR).inv₀ hR1).pow 2
  exact ⟨(hrc.mul (continuousAt_const.sub (hh.mul hrc))).div hD hD0,
    ((hru.add continuousAt_const).sub ((hh.mul hrc).mul hru)).div hD hD0,
    ((hh.mul (hru.pow 2)).neg).div hD hD0⟩

theorem feedback_curvature_continuous :
    ContinuousOn feedbackDC domain ∧ ContinuousOn feedbackDU domain := by
  have hs₁ : Summable (fun i => feedback i * (464 / Real.sqrt (bridge i))) := by
    convert feedback_div_root_summable.mul_left (464:ℝ) using 1
    funext i
    ring
  have hs₂ : Summable (fun i => feedback i * 224) := feedback_summable.mul_right 224
  constructor
  · intro p hp
    unfold ContinuousWithinAt feedbackDC
    refine tendsto_tsum_of_dominated_convergence hs₁ ?_ ?_
    · intro i
      obtain ⟨hA,hB,_⟩ := leaf_curvature_continuous (bridge_pos i) (bridge_small i) hp
      have h : ContinuousAt (fun q => feedback i • row (rcc (bridge i) q) (rcu (bridge i) q)) p := by
        unfold row
        fun_prop
      exact h.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with q hq i
      rw [norm_smul,Real.norm_of_nonneg (feedback_pos i).le]
      apply mul_le_mul_of_nonneg_left _ (feedback_pos i).le
      have h1 := row_norm_le (rcc (bridge i) q) (rcu (bridge i) q)
      obtain ⟨ha,hb,_⟩ := leaf_second_bounds (bridge_pos i) (bridge_small i) hq
      have h2 : (152:ℝ)≤152/Real.sqrt (bridge i) := by
        rw [le_div_iff₀ (bridge_root_pos i)]
        linarith [bridge_root_le_one i]
      calc
        _ ≤ 312 / Real.sqrt (bridge i) + 152 / Real.sqrt (bridge i) :=
          h1.trans (add_le_add ha (hb.trans h2))
        _ = _ := by rw [← add_div]; norm_num
  · intro p hp
    unfold ContinuousWithinAt feedbackDU
    refine tendsto_tsum_of_dominated_convergence hs₂ ?_ ?_
    · intro i
      obtain ⟨_,hA,hB⟩ := leaf_curvature_continuous (bridge_pos i) (bridge_small i) hp
      have h : ContinuousAt (fun q => feedback i • row (rcu (bridge i) q) (ruu (bridge i) q)) p := by
        unfold row
        fun_prop
      exact h.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with q hq i
      rw [norm_smul,Real.norm_of_nonneg (feedback_pos i).le]
      apply mul_le_mul_of_nonneg_left _ (feedback_pos i).le
      have h1 := row_norm_le (rcu (bridge i) q) (ruu (bridge i) q)
      obtain ⟨_,ha,hb⟩ := leaf_second_bounds (bridge_pos i) (bridge_small i) hq
      linarith [bridge_root_le_one i]

theorem feedback_parts_smooth : ContDiffOn ℝ 1 feedbackC domain ∧ ContDiffOn ℝ 1 feedbackU domain := by
  have he : (1 : WithTop ℕ∞) = 0+1 := by norm_num
  rw [he,contDiffOn_succ_iff_fderiv_of_isOpen domain_open,
    contDiffOn_succ_iff_fderiv_of_isOpen domain_open]
  constructor
  · refine ⟨fun p hp => (feedback_parts_deriv hp).1.differentiableAt.differentiableWithinAt,
      by norm_num,?_⟩
    exact (contDiffOn_zero.mpr feedback_curvature_continuous.1).congr
      (fun _ hp => (feedback_parts_deriv hp).1.fderiv)
  · refine ⟨fun p hp => (feedback_parts_deriv hp).2.differentiableAt.differentiableWithinAt,
      by norm_num,?_⟩
    exact (contDiffOn_zero.mpr feedback_curvature_continuous.2).congr
      (fun _ hp => (feedback_parts_deriv hp).2.fderiv)

theorem feedback_smooth : ContDiffOn ℝ 2 leafFeedback domain := by
  have he : (2 : WithTop ℕ∞) = 1+1 := by norm_num
  rw [he,contDiffOn_succ_iff_fderiv_of_isOpen domain_open]
  refine ⟨fun p hp => (feedback_hasFDerivAt hp).differentiableAt.differentiableWithinAt,
    by norm_num,?_⟩
  apply ContDiffOn.congr (f := fun p => row (feedbackC p) (feedbackU p)) ?_
    (fun _ hp => (feedback_hasFDerivAt hp).fderiv)
  have hA := feedback_parts_smooth.1
  have hB := feedback_parts_smooth.2
  unfold row
  fun_prop

#print axioms feedback_smooth
end
end BJR
