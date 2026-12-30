import NT.Analysis.CrackSupport.ActualSliceReference
import Mathlib.MeasureTheory.Function.L2Space

open Set Filter MeasureTheory
open scoped Interval ENNReal

namespace MumfordShah
noncomputable section

theorem testPeriod_le_one (j : ℕ) : testPeriod j ≤ 1 := by
  rw [testPeriod_eq]
  unfold radius
  linarith only [center_le j]

/-- The physical strip has width at most one, so its horizontal squared
error controls its L¹ error with no additional numerical factor. -/
theorem test_lintegral_abs_le_sqrt {j : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x => (f x)^2) volume (testLeft j) (testRight j)) :
    (∫⁻ x in testInterval j, ENNReal.ofReal |f x|) ≤
      ENNReal.ofReal (Real.sqrt (∫ x in testLeft j..testRight j, (f x)^2)) := by
  let m := (volume : Measure ℝ).restrict (testInterval j)
  let g (x : ℝ) := |f x|
  have hw := (test_left_lt_right j).le
  have hSq : Integrable (fun x => (f x)^2) m := (intervalIntegrable_iff_integrableOn_Ioo_of_le hw).mp hf
  have hSqg : Integrable (fun x => (g x)^2) m := by simpa only [g,sq_abs] using hSq
  have hgm : AEStronglyMeasurable g m := by
    have hg : g = fun x => Real.sqrt ((f x)^2) := by
      funext x
      exact (Real.sqrt_sq_eq_abs _).symm
    rw [hg]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable hSq.aemeasurable).aestronglyMeasurable
  have hLp : MemLp g 2 m := (memLp_two_iff_integrable_sq hgm).mpr hSqg
  letI : IsFiniteMeasure m := by
    change IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (testLeft j) (testRight j)))
    infer_instance
  have hIg : Integrable g m := hLp.integrable (by norm_num)
  have hone : MemLp (fun _ : ℝ => (1:ℝ)) 2 m := memLp_const _
  have h2 : ENNReal.ofReal 2 = (2:ℝ≥0∞) := by norm_num
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m) Real.HolderConjugate.two_two
    (f := g) (g := fun _ => 1) (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ => zero_le_one) (h2.symm ▸ hLp) (h2.symm ▸ hone)
  have hLen : (∫ _ : ℝ, (1:ℝ) ∂m) = testPeriod j := by
    rw [integral_const,smul_eq_mul,mul_one]
    change ((volume : Measure ℝ).restrict (Ioo (testLeft j) (testRight j))).real univ = _
    rw [MeasureTheory.measureReal_restrict_apply_univ,measureReal_def,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hw)]
    rfl
  have hI : (∫ x, (f x)^2 ∂m) = ∫ x in testLeft j..testRight j, (f x)^2 := by
    rw [intervalIntegral.integral_of_le hw,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  have hHolder' : (∫ x, g x ∂m) ≤ Real.sqrt (∫ x, (f x)^2 ∂m) * Real.sqrt (testPeriod j) := by
    simpa only [mul_one, Real.one_rpow, ← Real.sqrt_eq_rpow,
      Real.rpow_two, one_pow, g, sq_abs, hLen] using hHolder
  have hLen' : Real.sqrt (testPeriod j) ≤ 1 := by simpa using Real.sqrt_le_sqrt (testPeriod_le_one j)
  have hG : (∫ x, g x ∂m) ≤ Real.sqrt (∫ x in testLeft j..testRight j, (f x)^2) := by
    have h := mul_le_mul_of_nonneg_left hLen' (Real.sqrt_nonneg (∫ x, (f x)^2 ∂m))
    rw [mul_one] at h
    rw [← hI]
    exact hHolder'.trans h
  change (∫⁻ x, ENNReal.ofReal (g x) ∂m) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hIg (Eventually.of_forall fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hG

/-- The low-energy reference height has an explicit refit of its physical
cut list. Its squared error is at most the slice allowance divided by μ²;
almost every other actual slice is close to the same refit in L¹. -/
theorem AdmissiblePair.exists_test_transport_to_refit (P : AdmissiblePair)
    {μ δ κ M C : ℝ} (hμ : 0<μ) (j : ℕ) (hδ : 0≤δ) (hκ : δ<κ) (hM : 0≤M) (hC : 0≤C)
    (hTw : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y)))
    (hB : ∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z| ≤ M)
    (hE : P.stripEnergy (testInterval j) μ (2/μ) stripBaseImage ≤ ENNReal.ofReal (testReferenceCost hμ j+δ))
    (hCap : P.stripEnergy (testInterval j) μ (2/μ) stripBaseImage ≤ ENNReal.ofReal (2*C)) :
    ∃ y₀ ∈ Ioo (0:ℝ) 1, ∃ q : StripTrialChoice j,
      q.representsCuts (P.horizontalCuts j y₀) ∧
      stripTrialCost μ j q ≤ testReferenceCost hμ j+κ ∧
      (∫ x in testLeft j..testRight j, (P.fit (point x y₀)-stripTrialRefit μ j q x)^2) ≤ κ/μ^2 ∧
      ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
        (∫⁻ x in testInterval j, ENNReal.ofReal |P.fit (point x y₁)-stripTrialRefit μ j q x|) ≤
          ENNReal.ofReal ((5/4+2*M*μ*(C+1/4))*Real.sqrt δ + Real.sqrt (κ/μ^2)) := by
  obtain ⟨y,hy,hK,htw,hs,htr⟩ :=
    P.exists_test_transport_reference hμ j hδ hκ hM hC hTw hB hE hCap
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  obtain ⟨q,hq,hIq,hEq⟩ := P.exists_horizontalSlice_refit hμ j hy hK htw hFin
  let e := testReferenceCost hμ j
  let u := stripTrialRefit μ j q
  let d (x : ℝ) := P.fit (point x y)-u x
  let A := (5/4+2*M*μ*(C+1/4))*Real.sqrt δ
  have hκ₀ : 0 ≤ κ := hδ.trans hκ.le
  have hBudget := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal (add_nonneg (testReferenceCost_bounds hμ j).1 hκ₀)] at hBudget
  have hmin := (testReference_spec hμ j).2 q
  have hE₀ : 0 ≤ ∫ x in testLeft j..testRight j, (d x)^2 :=
    intervalIntegral.integral_nonneg_of_forall (test_left_lt_right j).le fun _ => sq_nonneg _
  have hSq : (∫ x in testLeft j..testRight j, (d x)^2) ≤ κ/μ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hμ)).mpr
    rw [mul_comm]
    change stripTrialCost μ j q + μ^2*(∫ x in testLeft j..testRight j, (d x)^2) ≤ _ at hEq
    linarith only [hEq,hBudget,hmin]
  have hcost : stripTrialCost μ j q ≤ e+κ := by
    have hne := mul_nonneg (sq_nonneg μ) hE₀
    change stripTrialCost μ j q + μ^2*(∫ x in testLeft j..testRight j, (d x)^2) ≤ _ at hEq
    linarith only [hEq,hBudget,hne]
  have hL := (test_lintegral_abs_le_sqrt hIq).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hSq))
  refine ⟨y,hy,q,hq,hcost,hSq,?_⟩
  have hA : 0≤A := by dsimp [A]; positivity
  filter_upwards [htr] with y' hy'
  let J := testInterval j
  let m := (volume : Measure ℝ).restrict J
  let F (x : ℝ) := ENNReal.ofReal |P.fit (point x y')-P.fit (point x y)|
  let H (x : ℝ) := ENNReal.ofReal |d x|
  have hMm : AEMeasurable H m := by
    have hh : Integrable (fun x => (d x)^2) m :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (test_left_lt_right j).le).mp hIq
    have he : H = fun x => ENNReal.ofReal (Real.sqrt ((d x)^2)) := by
      funext x
      rw [Real.sqrt_sq_eq_abs]
    rw [he]
    exact (ENNReal.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).comp_aemeasurable hh.aemeasurable
  calc
    (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y')-u x|) ≤ ∫⁻ x in J, F x + H x := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |P.fit (point x y')-u x| ≤
        ENNReal.ofReal |P.fit (point x y')-P.fit (point x y)| + ENNReal.ofReal |d x|
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      change |P.fit (point x y')-u x| ≤ |P.fit (point x y')-P.fit (point x y)| + |P.fit (point x y)-u x|
      exact abs_sub_le _ _ _
    _ = (∫⁻ x in J, F x) + (∫⁻ x in J, H x) := lintegral_add_right' _ hMm
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (Real.sqrt (κ/μ^2)) := add_le_add hy' hL
    _ = _ := (ENNReal.ofReal_add hA (Real.sqrt_nonneg _)).symm

#print axioms test_lintegral_abs_le_sqrt
#print axioms AdmissiblePair.exists_test_transport_to_refit

end
end MumfordShah
