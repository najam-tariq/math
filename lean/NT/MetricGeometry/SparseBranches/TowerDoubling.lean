import NT.MetricGeometry.SparseBranches.SmallBallMass
import Mathlib.MeasureTheory.Measure.Doubling

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace SparseBranching
noncomputable section

def sheetWeight (n : ℕ) : ℝ≥0∞ := (1/2:ℝ≥0∞)^n.sqrt

lemma sheetWeight_ne_zero (n : ℕ) : sheetWeight n≠0 := by
  unfold sheetWeight
  exact pow_ne_zero _ (by simp)

lemma sheetWeight_ne_top (n : ℕ) : sheetWeight n≠∞ := by
  unfold sheetWeight
  simp

lemma intervalLaw_ball_lower (x : RealPosition) {a r : ℝ}
    (_ha : 0≤a) (ha' : a≤1/2) (har : a<r) :
    ENNReal.ofReal a ≤ intervalLaw (Metric.ball x r) := by
  rw [intervalLaw_apply]
  by_cases hx : x.val≤1/2
  · have hvol : (volume : Measure ℝ) (Icc x.val (x.val+a))=ENNReal.ofReal a := by
      rw [Real.volume_Icc,add_sub_cancel_left]
    rw [← hvol]
    apply measure_mono
    intro y hy
    have hb : y∈Icc (0:ℝ) 1 := ⟨x.property.1.trans hy.1,by linarith only [hy.2,hx,ha']⟩
    refine ⟨⟨y,hb⟩,?_,rfl⟩
    change |y-x.val| < r
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith only [hy.2,har]
  · have hvol : (volume : Measure ℝ) (Icc (x.val-a) x.val)=ENNReal.ofReal a := by
      rw [Real.volume_Icc,sub_sub_cancel]
    rw [← hvol]
    apply measure_mono
    intro y hy
    have hx' : 1/2<x.val := lt_of_not_ge hx
    have hb : y∈Icc (0:ℝ) 1 := ⟨by linarith only [hy.1,hx',ha'],hy.2.trans x.property.2⟩
    refine ⟨⟨y,hb⟩,?_,rfl⟩
    change |y-x.val| < r
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith only [hy.1,har]

lemma levelLaw_ball_lower (n : ℕ) (p : Point n) {a r : ℝ}
    (ha : 0≤a) (ha' : a≤1/2) (har : a<r) :
    ENNReal.ofReal a*sheetWeight n≤levelLaw n (Metric.ball p r) := by
  let x := (pointRaw p).1
  let s := (pointRaw p).2
  have hsub : (fun y => pointAt y s) '' Metric.ball x r ⊆ Metric.ball p r := by
    rintro q ⟨y,hy,rfl⟩
    rw [← pointAt_pointRaw p]
    change dist (pointAt y s) (pointAt x s)<r
    rw [(pointAt_isometry s).dist_eq]
    exact hy
  refine le_trans ?_ (measure_mono hsub)
  rw [levelLaw_sheet_density n s Metric.isOpen_ball.measurableSet]
  exact mul_le_mul_left (intervalLaw_ball_lower x ha ha' har) _

lemma limitLaw_ball_lower (n : ℕ) (p : TowerLimit) {a r t : ℝ}
    (ha : 0≤a) (ha' : a≤1/2) (hat : a<t) (ht : t+distortionBudget n≤r) :
    ENNReal.ofReal a*sheetWeight n≤limitLaw (Metric.ball p r) := by
  have hsub : project n ⁻¹' Metric.ball (project n p) t ⊆ Metric.ball p r := by
    intro q hq
    have hh : dist (project n q) (project n p)<t := hq
    change dist q p<r
    exact (project_dist_error n q p).trans_lt ((add_lt_add_left hh _).trans_le ht)
  refine le_trans ?_ (measure_mono hsub)
  rw [← Measure.map_apply (project_measurable n) Metric.isOpen_ball.measurableSet,
    limitLaw_map_project]
  exact levelLaw_ball_lower n (project n p) ha ha' hat

lemma coarse_dyadic_level {r : ℝ} (hr : 0<r) (hsmall : r≤1/4) :
    ∃ n : ℕ, 4*r≤radius n ∧ radius n<8*r := by
  have hradius : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ k : ℕ, radius k<4*r :=
    (hradius.eventually (gt_mem_nhds (show 0<4*r by positivity))).exists
  have hfind := Nat.find_spec hex
  have hfind0 : Nat.find hex≠0 := by
    intro he
    rw [he,radius,pow_zero] at hfind
    linarith only [hfind,hsmall]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hfind0
  have h₁ : 4*r≤radius n := le_of_not_gt (Nat.find_min hex (by rw [hn]; omega))
  rw [hn,show n.succ=n+1 from rfl,radius_add] at hfind
  have hhalf : radius 1=(1/2:ℝ) := by norm_num [radius]
  rw [hhalf] at hfind
  exact ⟨n,h₁,by linarith only [hfind]⟩

lemma sqrt_add_five_le (n : ℕ) : (n+5).sqrt≤n.sqrt+2 := by
  have h := Nat.succ_le_succ_sqrt' n
  have heq : (n.sqrt+3)^2=(n.sqrt+1)^2+4*n.sqrt+8 := by ring
  have he : n+5<(n.sqrt+3)^2 := by rw [heq]; omega
  have hl := Nat.sqrt_lt'.2 he
  omega

lemma sheetWeight_five (n : ℕ) : sheetWeight n≤4*sheetWeight (n+5) := by
  have hb : (1/2:ℝ≥0∞)≤1 := by simp
  have hpow : (1/2:ℝ≥0∞)^(n.sqrt+2)≤(1/2)^(n+5).sqrt :=
    pow_le_pow_right_of_le_one' hb (sqrt_add_five_le n)
  have h2 : (2:ℝ≥0∞)*(1/2)=1 := by
    rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  have h4 : (4:ℝ≥0∞)*(1/2)^2=1 := by
    rw [show (4:ℝ≥0∞)=2^2 by norm_num,← mul_pow,h2,one_pow]
  calc
    sheetWeight n = 4*((1/2:ℝ≥0∞)^(n.sqrt+2)) := by
      rw [sheetWeight,pow_add,mul_left_comm 4,h4,mul_one]
    _ ≤ 4*sheetWeight (n+5) := mul_le_mul_right hpow _

lemma smallRadius_doubling (p : TowerLimit) {r : ℝ} (hr : 0<r) (hr' : r≤1/4) :
    limitLaw (Metric.ball p (2*r))≤128*limitLaw (Metric.ball p r) := by
  obtain ⟨n,hc,hc'⟩ := coarse_dyadic_level hr hr'
  have ht : distortionBudget (n+5)≤r/2 := by
    have hd := distortionBudget_le (n+5)
    rw [radius_add,show radius 5=(1/32:ℝ) by norm_num [radius]] at hd
    linarith only [hd,hc']
  have hl := limitLaw_ball_lower (n+5) p (a:=r/4) (r:=r) (t:=r/2)
    (by positivity) (by linarith) (by linarith) (by linarith only [ht])
  have hu := limitLaw_smallBall_le n p (r:=2*r) (by linarith only [hc])
  have he : (2:ℝ≥0∞)*ENNReal.ofReal (2*(2*r))=32*ENNReal.ofReal (r/4) := by
    calc
      _ = ENNReal.ofReal (2*(2*(2*r))) := by
        rw [ENNReal.ofReal_mul (p:=2) (q:=2*(2*r)) (by norm_num),ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (32*(r/4)) := by congr 1; ring
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rw [he,show (1/2:ℝ≥0∞)^n.sqrt=sheetWeight n from rfl] at hu
  calc
    _ ≤ 32*ENNReal.ofReal (r/4)*sheetWeight n := hu
    _ ≤ 32*ENNReal.ofReal (r/4)*(4*sheetWeight (n+5)) := mul_le_mul_right (sheetWeight_five n) _
    _ = 128*(ENNReal.ofReal (r/4)*sheetWeight (n+5)) := by
      rw [mul_assoc,mul_left_comm (ENNReal.ofReal (r/4)),← mul_assoc (32:ℝ≥0∞) 4]
      norm_num
    _ ≤ _ := mul_le_mul_right hl _

theorem limitLaw_openBall_doubling (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    limitLaw (Metric.ball p (2*r))≤128*limitLaw (Metric.ball p r) := by
  by_cases h : r≤1/4
  · exact smallRadius_doubling p hr h
  · have hl := limitLaw_ball_lower 5 p (a:=1/16) (t:=1/8) (r:=1/4)
      (by norm_num) (by norm_num) (by norm_num) (by
        have ht := distortionBudget_le 5
        norm_num [radius] at ht
        linarith only [ht])
    have hm := (measure_mono (μ:=limitLaw) (Metric.ball_subset_ball (le_of_lt (lt_of_not_ge h))
      (x:=p)))
    have hrate : ENNReal.ofReal (1/16:ℝ)*sheetWeight 5=(1/64:ℝ≥0∞) := by
      have hs : Nat.sqrt 5=2 := (Nat.eq_sqrt'.mpr (by norm_num : 2^2≤5 ∧ 5<(2+1)^2)).symm
      have hh : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [sheetWeight,hs,hh]
      rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num)]
      norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [hrate] at hl
    have hone : (1:ℝ≥0∞)≤128*(1/64:ℝ≥0∞) := by
      have he : (128:ℝ≥0∞)*(1/64)=ENNReal.ofReal (128*(1/64):ℝ) := by
        rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
        congr 1
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      rw [he]
      norm_num
    exact (prob_le_one).trans (hone.trans (mul_le_mul_right (hl.trans hm) _))

theorem limitLaw_closedBall_doubling (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    limitLaw (Metric.closedBall p (2*r))≤16384*limitLaw (Metric.closedBall p r) := by
  have hsub : Metric.closedBall p (2*r)⊆Metric.ball p (2*(2*r)) :=
    Metric.closedBall_subset_ball (by linarith only [hr])
  calc
    _ ≤ limitLaw (Metric.ball p (2*(2*r))) := measure_mono hsub
    _ ≤ 128*limitLaw (Metric.ball p (2*r)) := limitLaw_openBall_doubling p (by positivity)
    _ ≤ 128*(128*limitLaw (Metric.ball p r)) :=
      mul_le_mul_right (limitLaw_openBall_doubling p hr) _
    _ = 16384*limitLaw (Metric.ball p r) := by rw [← mul_assoc]; norm_num
    _ ≤ _ := mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _

instance limitLaw_isUnifLocDoubling : IsUnifLocDoublingMeasure limitLaw where
  exists_measure_closedBall_le_mul'' :=
    ⟨(16384:ℝ≥0), by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
      intro p
      exact limitLaw_closedBall_doubling p hr⟩

#print axioms limitLaw_openBall_doubling
#print axioms limitLaw_isUnifLocDoubling

end
end SparseBranching
