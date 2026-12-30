import NT.MetricGeometry.SparseBranches.SlopeDifferentiationAverages
import NT.MetricGeometry.SparseBranches.TangentMassPositive
import NT.MetricGeometry.SparseBranches.CheegerFromBaseChart

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace SparseBranching
noncomputable section

/-- A large residual at a nearby point forces a fixed positive mean
oscillation after dividing by radius. Lipschitz continuity spreads
it to a small ball, whose normalised mass is bounded by doubling. -/
theorem lower_scaledOscillation_of_separation {F : TowerLimit→ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (p q : TowerLimit) (hq : q≠p)
    {ε κ : ℝ} (hε : 0<ε) (hκ : 0<κ) (hκ' : κ≤1/4)
    (hK : (K:ℝ)*κ≤ε/8) (L : ℕ) (hL : (2:ℝ)^L*κ≥2)
    (hsep : ε*dist q p≤|F q-F p|) :
    ENNReal.ofReal (ε/8)*((128:ℝ≥0∞)^L)⁻¹ ≤
      scaledMeanOscillation F p (2*dist q p) := by
  let r := 2*dist q p
  have hr : 0<r := mul_pos (by norm_num) (dist_pos.mpr hq)
  let c := ballMean p r F
  have hsep' : ε*r/2≤dist (F q) (F p) := by
    rw [Real.dist_eq]
    dsimp only [r]
    linarith only [hsep]
  obtain ⟨z,hzp,hz⟩ : ∃ z : TowerLimit, dist z p≤r/2 ∧ ε*r/4≤dist (F z) c := by
    by_cases hq' : ε*r/4≤dist (F q) c
    · refine ⟨q,?_,hq'⟩
      dsimp only [r]
      linarith
    · have htri := dist_triangle (F q) c (F p)
      rw [dist_comm c] at htri
      exact ⟨p,by rw [dist_self]; positivity,by linarith only [htri,hsep',lt_of_not_ge hq']⟩
  let B := Metric.ball z (κ*r)
  have hB : B⊆Metric.ball p r := by
    intro y hy
    have h' : dist y z<κ*r := hy
    have htri := dist_triangle y z p
    have hsmall := mul_le_mul_of_nonneg_right hκ' hr.le
    change dist y p<r
    linarith only [h',htri,hzp,hsmall,hr]
  have hrec : Metric.ball p r⊆Metric.ball z ((2:ℝ)^L*(κ*r)) := by
    intro y hy
    have hy' : dist y p<r := hy
    have ht := dist_triangle y p z
    rw [dist_comm p z] at ht
    have hlarge := mul_le_mul_of_nonneg_right hL hr.le
    change dist y z < _
    rw [← mul_assoc]
    linarith only [hy',ht,hzp,hlarge,hr]
  have hμ := normalizedBallLaw_recenter_lower p z hr (mul_pos hκ hr) L hrec
  have hμ' : ((128:ℝ≥0∞)^L)⁻¹≤ballAverageMeasure p r B := by
    rw [ballAverageMeasure,Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr hB]
    exact hμ
  have hval (y : TowerLimit) (hy : y∈B) :
      ENNReal.ofReal ((ε/8)*r)≤edist (F y) c := by
    have htri := dist_triangle (F z) (F y) c
    rw [dist_comm (F z) (F y)] at htri
    have hFy := hF.dist_le_mul y z
    have hy' : dist y z<κ*r := hy
    have hK' := mul_le_mul_of_nonneg_right hK hr.le
    have hyK := mul_le_mul_of_nonneg_left hy'.le K.property
    have he : (K:ℝ)*(κ*r)=((K:ℝ)*κ)*r := by ring
    have hyK' : (K:ℝ)*dist y z≤((K:ℝ)*κ)*r := hyK.trans_eq he
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hz,htri,hFy,hyK',hK']
  have hint : ENNReal.ofReal ((ε/8)*r)*(((128:ℝ≥0∞)^L)⁻¹)≤meanOscillation p r F := by
    refine (mul_le_mul_right hμ' _).trans ?_
    rw [← setLIntegral_const (s:=B)]
    unfold meanOscillation
    have hsub := setLIntegral_mono' (μ:=ballAverageMeasure p r)
      (f:=fun _ => ENNReal.ofReal ((ε/8)*r))
      (g:=fun y => edist (F y) (ballMean p r F)) Metric.isOpen_ball.measurableSet hval
    exact hsub.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hR₀ : ENNReal.ofReal r≠0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hRtop : ENNReal.ofReal r≠∞ := ENNReal.ofReal_ne_top
  unfold scaledMeanOscillation
  rw [div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_left hint _)
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤ε/8)]
  have he :
      (ENNReal.ofReal (ε/8)*ENNReal.ofReal r)*(((128:ℝ≥0∞)^L)⁻¹)*(ENNReal.ofReal r)⁻¹ =
      (ENNReal.ofReal r*(ENNReal.ofReal r)⁻¹)*
        (ENNReal.ofReal (ε/8)*(((128:ℝ≥0∞)^L)⁻¹)) := by ac_rfl
  rw [he,ENNReal.mul_inv_cancel hR₀ hRtop,one_mul]
  simp only [div_eq_mul_inv]
  exact le_rfl

/-- A vanishing scaled mean oscillation of a Lipschitz residual
implies a first-order pointwise estimate in the full metric. -/
theorem tendsto_residual_of_scaledMean_zero {F : TowerLimit→ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (p : TowerLimit)
    (h : Tendsto (scaledMeanOscillation F p) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun q => (F q-F p)/dist q p) (𝓝[univ \ {p}] p) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let κ := min (1/4) (ε/(8*((K:ℝ)+1)))
  have hpos : 0<(K:ℝ)+1 := by positivity
  have hκ : 0<κ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hκ' : κ≤1/4 := min_le_left _ _
  have hK : (K:ℝ)*κ≤ε/8 := by
    have hm : κ≤ε/(8*((K:ℝ)+1)) := min_le_right _ _
    have hd := (le_div_iff₀ (show 0<8*((K:ℝ)+1) by positivity)).mp hm
    nlinarith only [hd,hκ.le]
  obtain ⟨L,hL⟩ := exists_nat_gt (2/κ)
  have h2 : (L:ℝ)≤(2:ℝ)^L := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1<(2:ℕ)) : L<2^L).le
  have hL' : (2:ℝ)^L*κ≥2 := (le_of_lt ((div_lt_iff₀ hκ).mp hL)).trans
    (mul_le_mul_of_nonneg_right h2 hκ.le)
  have hq : ∀ᶠ q in 𝓝[univ \ {p}] p, q≠p := by
    filter_upwards [self_mem_nhdsWithin (s:=univ \ {p})] with q hq
    exact hq.2
  have ht : Tendsto (fun q => 2*dist q p) (𝓝[univ \ {p}] p) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun q => (2:ℝ)*dist q p) :=
        continuous_const.mul (continuous_id.dist continuous_const)
      have ht : Tendsto (fun q => (2:ℝ)*dist q p) (𝓝[univ \ {p}] p)
          (𝓝 (2*dist p p)) := hc.continuousAt.continuousWithinAt
      simpa only [dist_self,mul_zero] using ht
    · filter_upwards [hq] with q hn
      exact mul_pos (by norm_num) (dist_pos.mpr hn)
  let c : ℝ≥0∞ := ENNReal.ofReal (ε/8)*((128:ℝ≥0∞)^L)⁻¹
  have hc : 0<c := ENNReal.mul_pos ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (ENNReal.inv_pos.mpr (by simp)).ne'
  have ht' := (h.comp ht).eventually (gt_mem_nhds hc)
  filter_upwards [hq,ht'] with q hn ho
  have hd := dist_pos.mpr hn
  change dist ((F q-F p)/dist q p) 0<ε
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hd,div_lt_iff₀ hd]
  by_contra! he
  exact (not_le_of_gt ho) (lower_scaledOscillation_of_separation hF p q hn hε hκ hκ' hK L hL' he)

theorem baseSlopeField_full_differential_ae {f : TowerLimit→ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∀ᵐ p ∂limitLaw, HasBaseDifferential f p (baseSlopeField f K p) := by
  filter_upwards [residual_scaledMeanOscillation_zero_ae hf] with p hp
  let a := baseSlopeField f K p
  have h := tendsto_residual_of_scaledMean_zero
    (slopeResidual_lipschitz hf a) p hp
  unfold HasBaseDifferential
  apply h.congr
  intro q
  apply congrArg (fun t : ℝ => t/dist q p)
  unfold slopeResidual
  ring

theorem limitLaw_hasBaseDifferentiabilityChart : HasBaseDifferentiabilityChart := by
  intro f K hf
  filter_upwards [baseSlopeField_full_differential_ae hf] with p hp
  exact ⟨baseSlopeField f K p,hp⟩

#print axioms baseSlopeField_full_differential_ae
#print axioms lower_scaledOscillation_of_separation
#print axioms limitLaw_hasBaseDifferentiabilityChart

end
end SparseBranching
