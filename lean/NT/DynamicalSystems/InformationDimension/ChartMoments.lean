import NT.DynamicalSystems.InformationDimension.ChartInformation

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

def varianceRemainder : ℝ := B.param.varianceRate * max B.param.a₀ B.param.a₁

theorem varianceRate_nonneg : 0 ≤ B.param.varianceRate :=
  div_nonneg (mul_nonneg B.param.v_pos.le (sq_nonneg _)) B.param.A_pos.le

theorem varianceRemainder_nonneg : 0 ≤ B.varianceRemainder :=
  mul_nonneg B.varianceRate_nonneg B.param.maxCost_pos.le

def overshootTerm (t : ℝ) (z : Address × ℝ) : ℝ :=
  B.param.h * (B.chartS t z - t)

def chartRemainder (C ε : ℝ) (z : Address × ℝ) : ℝ :=
  B.chartInformation ε z -
    ((log (1/ε)+B.param.h*stoppedScale C ε) + B.chartX (stoppedScale C ε) z)

set_option maxHeartbeats 800000 in
theorem chartRemainder_memLp {C ε : ℝ} (hε : 0<ε) (he : ε≤1) :
    MemLp (B.chartRemainder C ε) 2 B.chartLaw := by
  let t := stoppedScale C ε
  let a := log (1/ε)+B.param.h*t
  change MemLp (B.chartInformation ε - ((fun _ : Address × ℝ => a) + B.chartX t)) 2 B.chartLaw
  exact (B.chartInformation_memLp hε he).sub ((memLp_const a).add (B.chartX_memLp t))

theorem chartRemainder_eq (C ε : ℝ) (z : Address × ℝ) :
    B.chartRemainder C ε z = B.chartCellError C ε z + B.overshootTerm (stoppedScale C ε) z := by
  have he := B.param.walk_centered z.1 (B.param.stopTime (stoppedScale C ε) z.1)
  change B.chartX (stoppedScale C ε) z =
    B.chartJ (stoppedScale C ε) z - B.param.h*B.chartS (stoppedScale C ε) z at he
  unfold chartRemainder chartCellError overshootTerm
  rw [he]
  ring

theorem overshootTerm_square {t : ℝ} (ht : 0<t) (z : Address × ℝ) :
    (B.overshootTerm t z)^2 ≤ (B.param.h * max B.param.a₀ B.param.a₁)^2 := by
  have ha := B.param.hit_overshoot ht z.1
  change 0 ≤ B.chartS t z - t ∧ B.chartS t z - t < max B.param.a₀ B.param.a₁ at ha
  rw [overshootTerm,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2.le 2) (sq_nonneg _)

theorem chartRemainder_square {C : ℝ} (hC : 0<C) (hGap : sqrt 2 ≤ B.gap*C) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {ε : ℝ}, 0<ε → ε≤1 → 0 < stoppedScale C ε →
      (∫ z, (B.chartRemainder C ε z)^2 ∂B.chartLaw) ≤ U := by
  obtain ⟨V,hV,hE⟩ := B.chartCellError_square hC hGap
  let M := (B.param.h * max B.param.a₀ B.param.a₁)^2
  refine ⟨2*V+2*M,by dsimp [M]; positivity,fun {ε} hε he ht => ?_⟩
  let f := B.chartCellError C ε
  have hi : Integrable (fun z => (f z)^2) B.chartLaw :=
    (B.chartCellError_memLp hε he).integrable_sq
  have hi₂ : Integrable (fun z => 2*(f z)^2) B.chartLaw := hi.const_mul _
  have hpt (z : Address × ℝ) : (B.chartRemainder C ε z)^2 ≤ 2*(f z)^2+2*M := by
    rw [B.chartRemainder_eq]
    have h := B.overshootTerm_square ht z
    have hh := sq_nonneg (f z-B.overshootTerm (stoppedScale C ε) z)
    change (f z + B.overshootTerm (stoppedScale C ε) z)^2 ≤ _
    nlinarith only [h,hh]
  have hh := integral_mono (B.chartRemainder_memLp hε he).integrable_sq
    (show Integrable (fun z => 2*(f z)^2+2*M) B.chartLaw from hi₂.add (integrable_const _)) hpt
  rw [integral_add hi₂ (integrable_const (2*M)),integral_const,integral_const_mul] at hh
  have hs := hE hε he
  simp only [probReal_univ,one_smul] at hh
  linarith only [hh,hs]

lemma integral_abs_le_one_add_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    |∫ z, F z ∂μ| ≤ 1 + ∫ z, (F z)^2 ∂μ := by
  have hi := hF.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  apply abs_integral_le_integral_abs.trans
  have h := integral_mono hi.abs ((integrable_const (1:ℝ)).add hF.integrable_sq)
    (fun z => show |F z| ≤ 1+(F z)^2 by
      nlinarith only [sq_abs (F z),sq_nonneg (|F z|-1/2)])
  rw [integral_add' (integrable_const (1:ℝ)) hF.integrable_sq,integral_const] at h
  simpa only [probReal_univ,one_smul] using h

/-- The actual grid information has the mean and variance bounds needed
at the moderate scale. The variance error is of order `r²` when `t=r⁴`. -/
theorem chart_moment_bounds {C : ℝ} (hC : 0<C) (hGap : sqrt 2 ≤ B.gap*C) :
    ∃ M V : ℝ, 0 ≤ M ∧ 0 ≤ V ∧ ∀ {r ε : ℝ}, 1≤r → 0<ε → ε≤1 →
      stoppedScale C ε = r^4 →
      |(∫ z, B.chartInformation ε z ∂B.chartLaw) - (log (1/ε)+B.param.h*r^4)| ≤ M ∧
      |Var[B.chartInformation ε; B.chartLaw]-B.param.varianceRate*r^4| ≤ V*r^2 := by
  obtain ⟨U,hU,hBound⟩ := B.chartRemainder_square hC hGap
  let P := B.param
  let V := P.varianceRate+2*B.varianceRemainder+2*U
  refine ⟨1+U,V,by linarith only [hU],?_,?_⟩
  · exact add_nonneg (add_nonneg B.varianceRate_nonneg
      (mul_nonneg (by norm_num) B.varianceRemainder_nonneg)) (mul_nonneg (by norm_num) hU)
  intro r ε hr hε hε₁ ht
  let t := stoppedScale C ε
  let base := log (1/ε)+P.h*t
  let Y := B.chartRemainder C ε
  let X := B.chartX t
  have htpos : 0<t := by rw [show t = r^4 from ht]; positivity
  have hY := B.chartRemainder_memLp (C := C) hε hε₁
  have hX := B.chartX_memLp t
  have he : B.chartInformation ε = fun z => base+(X z+Y z) := by
    funext z
    change B.chartInformation ε z = base + (X z + (B.chartInformation ε z-(base+X z)))
    ring
  have hs := hBound hε hε₁ htpos
  have hm₀ := integral_abs_le_one_add_square hY
  have hm : |∫ z, Y z ∂B.chartLaw| ≤ 1+U := by
    change |∫ z, B.chartRemainder C ε z ∂B.chartLaw| ≤ 1+U
    linarith only [hm₀,hs]
  have hv : |Var[X; B.chartLaw]-P.varianceRate*r^4| ≤ B.varianceRemainder := by
    rw [← ht]
    exact B.chartX_var htpos
  have hbase : base = log (1/ε)+P.h*r^4 := by dsimp [base,t]; rw [ht]
  rw [he,← hbase]
  exact ⟨transfer_mean hX hY base (B.chartX_mean t) hm,
    transfer_variance hX hY base hr B.varianceRate_nonneg B.varianceRemainder_nonneg hU hv hs⟩

#print axioms Strips.chart_moment_bounds

end Strips
end
end FOY
