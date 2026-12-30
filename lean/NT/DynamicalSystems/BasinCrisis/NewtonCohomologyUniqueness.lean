import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyLoss

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function
noncomputable section

private theorem cohomology_zero_period {s α : ℝ} {f : NewtonAnalytic s}
    (hf : newtonCohomology s α f = 0) :
    Periodic (stripExtend f.val) (α : ℂ) := by
  intro z
  by_cases hz : z ∈ fourierStrip s
  · have hz' := strip_real_add_mem hz α
    rw [stripExtend_apply _ hz, stripExtend_apply _ hz']
    have h := congrArg (fun u : NewtonAnalytic s => u.val ⟨z,hz⟩) hf
    change f.val ⟨z,hz⟩ - f.val ⟨z+(α:ℂ),hz'⟩ = 0 at h
    exact (sub_eq_zero.mp h).symm
  · have hz' : z+(α:ℂ) ∉ fourierStrip s := by simpa [fourierStrip] using hz
    classical
    simp only [stripExtend, dif_neg hz, dif_neg hz']

private theorem integer_mode_unit (k : ℤ) : rotationDivisor 1 k + 1 = 1 := by
  rw [rotationDivisor, sub_add_cancel, mul_one]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem stripCoefficient_zero_of_double_period {R α : ℝ}
    {f : NewtonAnalytic R} (hrot : Periodic (stripExtend f.val) (α : ℂ))
    {k : ℤ} (hdiv : rotationDivisor α (-k) ≠ 0) :
    stripFourierCoeff (stripExtend f.val) k 0 = 0 := by
  let W := fun x : ℝ => stripExtend f.val (x : ℂ) * fourierMode (-k) (x : ℂ)
  let h := rotationDivisor α (-k)+1
  have hp : Periodic W 1 := by
    intro x
    simp only [W, Complex.ofReal_add, Complex.ofReal_one, stripExtend_periodic f.property.2 _]
    rw [← Complex.ofReal_one, fourierMode_add_real, integer_mode_unit, mul_one]
  have hshift (x : ℝ) : W (x+α) = W x*h := by
    simp only [W, Complex.ofReal_add, hrot _, fourierMode_add_real, h, mul_assoc]
  have hI := hp.intervalIntegral_add_eq α 0
  have hi₀ : (∫ x : ℝ in 0..1, W (x+α)) = ∫ x : ℝ in 0..1, W x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [add_zero, zero_add, add_comm] using hI
  rw [show (fun x : ℝ => W (x+α)) = (fun x => W x*h) from funext hshift] at hi₀
  let a := ∫ x : ℝ in 0..1, W x
  have he : a*h = a :=
    (intervalIntegral.integral_mul_const (a := (0:ℝ)) (b := 1)
      (μ := MeasureTheory.volume) h W).symm.trans hi₀
  have hz : a * rotationDivisor α (-k) = 0 := by
    change a * (rotationDivisor α (-k)+1) = a at he
    linear_combination he
  have ha : a = 0 := (mul_eq_zero.mp hz).resolve_right hdiv
  simpa only [a,W,stripFourierCoeff,Complex.ofReal_zero,zero_mul,add_zero] using ha

/-- There is no kernel in the mean-zero periodic analytic space for
the Diophantine shift. At every nonzero Fourier frequency, invariance
forces the coefficient to vanish; the zero mode is the actual mean. -/
theorem newton_cohomology_zero_normalized {s α γ τ : ℝ} (hs : 0 < s)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (f : NewtonAnalytic s)
    (he : newtonCohomology s α f = 0) (hm : newtonMean hs f = 0) : f = 0 := by
  let g := stripExtend f.val
  have h0 : stripFourierCoeff g 0 0 = 0 := by
    have h' : stripMean hs f.val = 0 := hm
    rw [stripMean_unfold] at h'
    simpa [g, stripFourierCoeff, fourierMode] using h'
  have hg (k : ℤ) : stripFourierCoeff g k 0 = 0 := by
    by_cases hk : k = 0
    · simpa only [hk] using h0
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      have hNat : 0 < (-k).natAbs := by omega
      have hn : 0 < 4*(γ / ((-k).natAbs:ℝ)^τ) := by positivity
      exact stripCoefficient_zero_of_double_period (cohomology_zero_period he)
        (norm_pos_iff.mp (hn.trans_le (diophantine_signed_divisor hα hnk)))
  apply Subtype.ext
  ext z
  let r := (|((z:ℂ)).im|+s)/2
  have hzr : |((z:ℂ)).im| ≤ r := by
    have hz := z.property
    change |((z:ℂ)).im| < s at hz
    dsimp [r]
    linarith
  have hrs : r < s := by
    have hz := z.property
    change |((z:ℂ)).im| < s at hz
    dsimp [r]
    linarith
  have hsum : Summable (fun k => ‖stripFourierCoeff g k 0‖ * fourierWeight r k) := by simp [hg]
  have heq := fourierSeries_recovers_analytic hrs f.property.1 (stripExtend_periodic f.property.2) hsum hzr
  change fourierSeries (fun k => stripFourierCoeff g k 0) (z:ℂ) = g (z:ℂ) at heq
  rw [show g (z:ℂ) = f.val z from stripExtend_apply _ z.property] at heq
  simpa only [fourierSeries,hg,zero_mul,tsum_zero] using heq.symm

theorem newton_cohomology_normalized_unique {s α γ τ : ℝ} (hs : 0 < s)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {u v : NewtonAnalytic s}
    (he : newtonCohomology s α u = newtonCohomology s α v)
    (hm : newtonMean hs u = newtonMean hs v) : u = v := by
  apply sub_eq_zero.mp
  apply newton_cohomology_zero_normalized hs hγ hα
  · rw [map_sub, he, sub_self]
  · rw [map_sub, hm, sub_self]

/-- A normalized response found on one interior strip has exactly the
same restriction as any normalized response computed directly on a
smaller strip. This allows pivot estimates to use fixed widths. -/
theorem newton_normalized_response_restrict {R s α γ τ : ℝ} (hs : 0 < s) (h : s ≤ R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {u : NewtonAnalytic R} {v : NewtonAnalytic s}
    (he : newtonCohomology s α v = newtonRestrict h (newtonCohomology R α u))
    (hm : newtonMean hs v = newtonMean (hs.trans_le h) u) :
    v = newtonRestrict h u := by
  apply newton_cohomology_normalized_unique hs hγ hα
  · rw [← newtonRestrict_cohomology]; exact he
  · rw [newtonRestrict_mean]; exact hm

#print axioms newton_cohomology_zero_normalized
#print axioms newton_cohomology_normalized_unique
#print axioms newton_normalized_response_restrict

end
end CoupledNewtonData
end BasinCrisis
