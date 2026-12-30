import NT.MetricGeometry.SparseBranches.BoxPairEnergy
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
namespace SparseBranching
noncomputable section

lemma baseWindow_eq_min (x : RealPosition) (r : ℝ) :
    Metric.closedBall x r=Metric.closedBall x (min r 1) := by
  ext y
  change dist y x≤r ↔ dist y x≤min r 1
  have he : dist y x≤1 := by
    change |y.val-x.val|≤1
    exact abs_le.mpr ⟨by linarith [y.property.1,x.property.2],by linarith [x.property.1,y.property.2]⟩
  exact ⟨fun hy => le_min hy he,fun hy => hy.trans (min_le_left _ _)⟩

lemma localBoxLaw_eq_min {n R : ℕ} {x : RealPosition} {b : BitStream}
    (s : AccessibleSheet n x R (finiteBits n b)) (r : ℝ) :
    localBoxLaw s r=localBoxLaw s (min r 1) := by
  unfold localBoxLaw
  rw [baseWindow_eq_min x r]

lemma pairEnergy_weightedSum_bound {ι : Type} [Fintype ι] {f : TowerLimit→ℝ}
    (hf : Continuous f) (μ : ι→Measure TowerLimit) [∀ i, IsFiniteMeasure (μ i)]
    (w M : ℝ≥0∞) (hM : ∀ s t, pairEnergy f (μ s) (μ t)≤M) :
    pairEnergy f (Measure.sum (fun i => w • μ i)) (Measure.sum (fun i => w • μ i))≤
      (Fintype.card ι:ℝ≥0∞)*(Fintype.card ι:ℝ≥0∞)*(w*(w*M)) := by
  unfold pairEnergy
  rw [lintegral_sum_measure]
  have hI (i : ι) :
      (∫⁻ p, ∫⁻ q, edist (f p) (f q) ∂(Measure.sum fun j => w • μ j) ∂(w • μ i))≤
        (Fintype.card ι:ℝ≥0∞)*(w*(w*M)) := by
    simp_rw [lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul]
    have hmeas (j : ι) : Measurable (fun p => w*∫⁻ q, edist (f p) (f q) ∂μ j) :=
      measurable_const.mul (pairEnergy_inner_measurable hf (μ j))
    rw [lintegral_tsum (fun j => (hmeas j).aemeasurable)]
    simp_rw [lintegral_const_mul _ (pairEnergy_inner_measurable hf _)]
    rw [← ENNReal.tsum_mul_left]
    have hh : (∑' j : ι, w*(w*pairEnergy f (μ i) (μ j)))≤
        ∑' _ : ι, w*(w*M) :=
      ENNReal.tsum_le_tsum fun j => mul_le_mul_right (mul_le_mul_right (hM i j) _) _
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    simpa only [tsum_fintype,pairEnergy] using hh
  refine (ENNReal.tsum_le_tsum hI).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem meanOscillation_le_pairEnergy (p : TowerLimit) {r : ℝ} (hr : 0<r)
    {f : TowerLimit→ℝ} (hf : Continuous f) :
    meanOscillation p r f≤pairEnergy f (ballAverageMeasure p r) (ballAverageMeasure p r) := by
  let μ := ballAverageMeasure p r
  letI : IsProbabilityMeasure μ := ballAverageMeasure_probability p hr
  have hcompact : HasCompactSupport f :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport hcompact
  unfold meanOscillation pairEnergy
  apply lintegral_mono
  intro x
  have hfun : Integrable (fun q => f x-f q) μ := (integrable_const _).sub hfi
  have he : (∫ q, f x-f q ∂μ)=f x-ballMean p r f := by
    rw [integral_sub (integrable_const _) hfi,integral_const,probReal_univ,one_smul]
    rfl
  have hn := ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm
    (μ:=μ) (fun q => f x-f q))
  rw [he,ofReal_integral_norm_eq_lintegral_enorm hfun,Real.norm_eq_abs] at hn
  change edist (f x) (ballMean p r f)≤∫⁻ q, edist (f x) (f q) ∂μ
  rw [edist_dist,Real.dist_eq]
  simpa only [← edist_eq_enorm_sub] using hn

lemma pairEnergy_smul (f : TowerLimit→ℝ) (μ ν : Measure TowerLimit) (c : ℝ≥0∞)
    (hν : Measurable (fun p => ∫⁻ q, edist (f p) (f q) ∂ν)) :
    pairEnergy f (c • μ) (c • ν)=c*(c*pairEnergy f μ ν) := by
  unfold pairEnergy
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul _ hν]

lemma ballAverageMeasure_eq (p : TowerLimit) (r : ℝ) :
    ballAverageMeasure p r=(limitLaw (Metric.ball p r))⁻¹ •
      limitLaw.restrict (Metric.ball p r) := by
  rw [ballAverageMeasure,normalizedBallLaw,Measure.restrict_smul]

/-- A uniform estimate of unnormalized pairs in the actual ball.
Both appearances of the restricted measure and the enlarged-ball
gradient integral are over the actual reference law. -/
theorem ball_pairEnergy_horizontalControl {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g) (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    pairEnergy f (limitLaw.restrict (Metric.ball p r)) (limitLaw.restrict (Metric.ball p r))≤
      (3604480:ℝ≥0∞)*ENNReal.ofReal r*limitLaw (Metric.ball p r)*
        (∫⁻ q in Metric.ball p (64*r), g q ∂limitLaw) := by
  obtain ⟨⟨x,b⟩,rfl⟩ := streamPoint_surjective p
  change pairEnergy f (limitLaw.restrict (Metric.ball (horizontalSheet b x) r))
    (limitLaw.restrict (Metric.ball (horizontalSheet b x) r)) ≤ _
  let p := horizontalSheet b x
  let u := min r 1
  have hu : 0<u := lt_min hr zero_lt_one
  have hur : u≤r := min_le_left _ _
  obtain ⟨n,⟨_,hn⟩,hcard,hcov,hgeo⟩ := local_prefix_box_geometry x b hr
  let I := AccessibleSheet n x 2 (finiteBits n b)
  let w := prefixWeight n.sqrt
  let G := ∫⁻ q in Metric.ball p (64*r), g q ∂limitLaw
  let m := limitLaw (Metric.ball p r)
  let μ (s : I) := localBoxLaw s u
  have hdom : limitLaw.restrict (Metric.ball p r)≤Measure.sum (fun s : I => w • μ s) := by
    refine (localBall_le_weightedBoxes hcov).trans_eq ?_
    apply congrArg Measure.sum
    funext s
    exact congrArg (fun ν : Measure TowerLimit => w • ν) (localBoxLaw_eq_min s r)
  have hpair (s t : I) : pairEnergy f (μ s) (μ t)≤
        ENNReal.ofReal (220*u^2)*(w⁻¹*G) := by
    apply box_pairEnergy_le_ball hf hg s t hu.le hn
    intro y hy c hc
    exact hgeo y c (hy.trans (mul_le_mul_of_nonneg_left hur (by norm_num))) hc
  have hC : (Fintype.card I : ℝ≥0∞)≤32 := by exact_mod_cast hcard
  have hcount : (Fintype.card I : ℝ≥0∞)*(Fintype.card I : ℝ≥0∞)≤1024 := by
    exact (mul_le_mul_left hC _).trans ((mul_le_mul_right hC _).trans_eq (by norm_num))
  have h0 : w≠0 := prefixWeight_ne_zero _
  have hT : w≠∞ := prefixWeight_ne_top _
  have hcancel : w*(w*(ENNReal.ofReal (220*u^2)*(w⁻¹*G)))=
      ENNReal.ofReal (220*u^2)*(w*G) := by
    calc
      _ = (w*w⁻¹)*(ENNReal.ofReal (220*u^2)*(w*G)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 hT,one_mul]
  have hbase : ENNReal.ofReal u*w≤16*m := by
    have hl := localBall_lower_prefixWeight p n hr hn
    apply le_trans _ (mul_le_mul_right hl (16:ℝ≥0∞))
    have he : (16:ℝ≥0∞)*ENNReal.ofReal (u/16)=ENNReal.ofReal u := by
      rw [← show ENNReal.ofReal (16:ℝ)=16 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),show 16*(u/16)=u by ring]
    change ENNReal.ofReal u*w≤16*(ENNReal.ofReal (u/16)*w)
    rw [← mul_assoc,he]
  have hfactor : ENNReal.ofReal (220*u^2)=(220:ℝ≥0∞)*(ENNReal.ofReal u*ENNReal.ofReal u) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤220),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow hu.le,pow_two]
  change pairEnergy f (limitLaw.restrict (Metric.ball p r)) (limitLaw.restrict (Metric.ball p r))≤
      (3604480:ℝ≥0∞)*ENNReal.ofReal r*m*G
  haveI (s : I) : IsFiniteMeasure (μ s) := localBoxLaw_finite s u
  calc
    _ ≤ pairEnergy f (Measure.sum (fun s => w • μ s)) (Measure.sum (fun s => w • μ s)) :=
      pairEnergy_mono f hdom hdom
    _ ≤ (Fintype.card I:ℝ≥0∞)*(Fintype.card I:ℝ≥0∞)*
      (w*(w*(ENNReal.ofReal (220*u^2)*(w⁻¹*G)))) := pairEnergy_weightedSum_bound hf μ w _ hpair
    _ ≤ 1024*(ENNReal.ofReal (220*u^2)*(w*G)) := by
      rw [hcancel]
      exact mul_le_mul_left hcount _
    _ = (1024*220:ℝ≥0∞)*(ENNReal.ofReal u*((ENNReal.ofReal u*w)*G)) := by
      rw [hfactor]
      ac_rfl
    _ ≤ (1024*220:ℝ≥0∞)*(ENNReal.ofReal r*((16*m)*G)) := by
      apply mul_le_mul_right _ _
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hur) _).trans (mul_le_mul_right
        (mul_le_mul_left hbase _) _)
    _ = _ := by
      calc
        _ = (1024*220*16:ℝ≥0∞)*ENNReal.ofReal r*m*G := by ac_rfl
        _ = _ := by norm_num

/-- A uniform estimate of unnormalized pairs in the actual ball.
Both appearances of the restricted measure and the enlarged-ball
gradient integral are over the actual reference law. -/
theorem ball_pairEnergy_upperGradient {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsArcUpperGradient f g) (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    pairEnergy f (limitLaw.restrict (Metric.ball p r)) (limitLaw.restrict (Metric.ball p r))≤
      (3604480:ℝ≥0∞)*ENNReal.ofReal r*limitLaw (Metric.ball p r)*
        (∫⁻ q in Metric.ball p (64*r), g q ∂limitLaw) :=
  ball_pairEnergy_horizontalControl hf hg.horizontalControl p hr

/-- The version tested on bounded continuous functions in the source;
continuity on this compact space implies boundedness. -/
def WeakPoincareForContinuous (q : ℝ) : Prop :=
  ∃ Λ : ℝ, 1≤Λ ∧ ∀ R : ℝ, 0<R → ∃ C : ℝ≥0∞, 0<C ∧ C≠∞ ∧
    ∀ (p : TowerLimit) (r : ℝ), 0<r → r≤R →
    ∀ (f : TowerLimit→ℝ) (g : TowerLimit→ℝ≥0∞), Continuous f →
    IsArcUpperGradient f g →
      meanOscillation p r f≤C*ENNReal.ofReal r*
        (∫⁻ x, g x ^ q ∂ballAverageMeasure p (Λ*r)) ^ (1/q : ℝ)

/-- Mean oscillation can be tested against a horizontal-only control
on this particular inverse limit. -/
theorem horizontal_meanOscillation_bound {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g) (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    meanOscillation p r f≤(3604480:ℝ≥0∞)*128^6*ENNReal.ofReal r*
      ∫⁻ y, g y ∂ballAverageMeasure p (64*r) := by
  let μ := limitLaw.restrict (Metric.ball p r)
  let m := limitLaw (Metric.ball p r)
  let M := limitLaw (Metric.ball p (64*r))
  let G := ∫⁻ q in Metric.ball p (64*r), g q ∂limitLaw
  have h0 : m≠0 := originalBallMass_ne_zero p hr
  have ht : m≠∞ := measure_ne_top _ _
  have hM0 : M≠0 := originalBallMass_ne_zero p (by positivity)
  have hMt : M≠∞ := measure_ne_top _ _
  have hM : M≤(128:ℝ≥0∞)^6*m := by
    have h := limitLaw_ball_pow_doubling p hr 6
    norm_num at h ⊢
    exact h
  have hratio : m⁻¹*M≤(128:ℝ≥0∞)^6 := by
    refine (mul_le_mul_right hM _).trans_eq ?_
    rw [mul_left_comm,ENNReal.inv_mul_cancel h0 ht,mul_one]
  have htarget : (∫⁻ q, g q ∂ballAverageMeasure p (64*r))=M⁻¹*G := by
    rw [ballAverageMeasure_eq,lintegral_smul_measure,smul_eq_mul]
  rw [htarget]
  calc
    _ ≤ pairEnergy f (ballAverageMeasure p r) (ballAverageMeasure p r) :=
      meanOscillation_le_pairEnergy p hr hf
    _ = m⁻¹*(m⁻¹*pairEnergy f μ μ) := by
      rw [ballAverageMeasure_eq]
      exact pairEnergy_smul f μ μ m⁻¹ (pairEnergy_inner_measurable hf μ)
    _ ≤ m⁻¹*(m⁻¹*((3604480:ℝ≥0∞)*ENNReal.ofReal r*m*G)) :=
      mul_le_mul_right (mul_le_mul_right (ball_pairEnergy_horizontalControl hf hg p hr) _) _
    _ = (3604480:ℝ≥0∞)*ENNReal.ofReal r*(m⁻¹*M)*(M⁻¹*G) := by
      calc
        _ = (m⁻¹*m)*((3604480:ℝ≥0∞)*ENNReal.ofReal r*(m⁻¹*G)) := by ac_rfl
        _ = (3604480:ℝ≥0∞)*ENNReal.ofReal r*(m⁻¹*G) := by rw [ENNReal.inv_mul_cancel h0 ht,one_mul]
        _ = _ := by
          rw [show (3604480:ℝ≥0∞)*ENNReal.ofReal r*(m⁻¹*M)*(M⁻¹*G)=
            (M*M⁻¹)*((3604480:ℝ≥0∞)*ENNReal.ofReal r*(m⁻¹*G)) by ac_rfl,
            ENNReal.mul_inv_cancel hM0 hMt,one_mul]
    _ ≤ (3604480:ℝ≥0∞)*ENNReal.ofReal r*(128:ℝ≥0∞)^6*(M⁻¹*G) :=
      mul_le_mul_left (mul_le_mul_right hratio _) _
    _ = _ := by ac_rfl

theorem limitLaw_weakPoincare_continuous_one : WeakPoincareForContinuous 1 := by
  refine ⟨64,by norm_num,?_⟩
  intro R _
  let C := (3604480:ℝ≥0∞)*128^6
  have hc : 0<C := by
    unfold C
    exact ENNReal.mul_pos (by norm_num) (pow_ne_zero _ (by norm_num))
  have hct : C≠∞ := ENNReal.mul_ne_top (by simp) (by simp)
  refine ⟨C,hc,hct,?_⟩
  intro p r hr hrR f g hf hg
  simpa only [C,ENNReal.rpow_one,div_one] using
    horizontal_meanOscillation_bound hf hg.horizontalControl p hr

theorem weakPoincare_continuous_implies_lipschitz {q : ℝ}
    (h : WeakPoincareForContinuous q) : WeakPoincareForLipschitz q := by
  obtain ⟨Λ,hΛ,h⟩ := h
  refine ⟨Λ,hΛ,?_⟩
  intro R hR
  obtain ⟨C,hC,hCt,hR'⟩ := h R hR
  refine ⟨C,hC,hCt,?_⟩
  intro p r hr hrr f g K hf hg
  exact hR' p r hr hrr f g hf.continuous hg

theorem limitLaw_weakPoincare_one : WeakPoincareForLipschitz 1 :=
  weakPoincare_continuous_implies_lipschitz limitLaw_weakPoincare_continuous_one

theorem limitLaw_weakPoincare_two : WeakPoincareForLipschitz 2 :=
  weakPoincare_lipschitz_one_implies_two limitLaw_weakPoincare_one

#print axioms horizontal_meanOscillation_bound
#print axioms ball_pairEnergy_upperGradient
#print axioms limitLaw_weakPoincare_continuous_one
#print axioms limitLaw_weakPoincare_one
#print axioms limitLaw_weakPoincare_two

end
end SparseBranching
