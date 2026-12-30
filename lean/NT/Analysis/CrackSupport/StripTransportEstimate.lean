import NT.Analysis.CrackSupport.StripEnergy
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

private theorem scaled_area_bound {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) {A : ℝ≥0∞}
    (h : ENNReal.ofReal (2/μ) * A ≤ ENNReal.ofReal c) : A ≤ ENNReal.ofReal (μ*c/2) := by
  let q := ENNReal.ofReal (2/μ)
  have hq : q ≠ 0 := by
    change ENNReal.ofReal (2/μ) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (div_pos (by norm_num) hμ)).ne'
  have he : ENNReal.ofReal (μ*c/2) * q = ENNReal.ofReal c := by
    change ENNReal.ofReal (μ*c/2) * ENNReal.ofReal (2/μ) = _
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ μ*c/2)]
    congr 1
    field_simp
  apply (ENNReal.mul_le_mul_iff_left hq ENNReal.ofReal_ne_top).mp
  rw [he,mul_comm]
  exact h

/-- The exact strip slicing identity bounds the vertical bulk energy and
tilt by the excess over any verified horizontal reference lower bound. -/
theorem AdmissiblePair.strip_excess_bounds (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {μ e δ : ℝ} (hμ : 0 < μ) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    {g : Plane → ℝ} (hg : Measurable g)
    (hS : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), ENNReal.ofReal e ≤ P.horizontalSliceEnergy J μ (2/μ) g y)
    (hE : P.stripEnergy J μ (2/μ) g ≤ ENNReal.ofReal (e+δ)) :
    P.stripVerticalL2 J ≤ ENNReal.ofReal δ ∧
      P.cracks.patchTilt (stripRegion J) 1 ≤ ENNReal.ofReal (μ*δ/2) := by
  have hSlice : ENNReal.ofReal e ≤ ∫⁻ y in Ioo (0:ℝ) 1, P.horizontalSliceEnergy J μ (2/μ) g y := by
    have h := lintegral_mono_ae hS
    simpa [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo] using h
  have hs : ENNReal.ofReal e + (P.stripVerticalL2 J + ENNReal.ofReal (2/μ)*P.cracks.patchTilt (stripRegion J) 1) ≤
      ENNReal.ofReal e + ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add he hδ]
    apply le_trans _ hE
    rw [P.stripEnergy_split hJ hJsq μ (2/μ) hg,add_assoc]
    exact add_le_add hSlice le_rfl
  have hh := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hs
  refine ⟨le_self_add.trans hh, scaled_area_bound hμ hδ (le_add_self.trans hh)⟩

/-- The actual cut length is bounded by the strip energy and its positive
price. This formulation writes a bound `2*C` on energy as length `C*μ`. -/
theorem AdmissiblePair.strip_length_budget (P : AdmissiblePair) (J : Set ℝ) {μ C : ℝ}
    (hμ : 0 < μ) (hC : 0 ≤ C) (g : Plane → ℝ)
    (hE : P.stripEnergy J μ (2/μ) g ≤ ENNReal.ofReal (2*C)) :
    μH[1] (stripRegion J ∩ P.cracks.cut) ≤ ENNReal.ofReal (C*μ) := by
  have hL : ENNReal.ofReal (2/μ) * μH[1] (stripRegion J ∩ P.cracks.cut) ≤ ENNReal.ofReal (2*C) :=
    le_add_self.trans hE
  have hh := scaled_area_bound hμ (by positivity : 0 ≤ 2*C) hL
  convert hh using 2
  ring

private theorem abs_le_young (d : ℝ) {r : ℝ} (hr : 0 < r) : |d| ≤ r + (1/(4*r))*d^2 := by
  have hR : 0 < 4*r := by positivity
  apply (mul_le_mul_iff_of_pos_right hR).mp
  have he : (r + (1/(4*r))*d^2)*(4*r) = 4*r^2+d^2 := by
    field_simp [hr.ne']
  rw [he]
  nlinarith only [sq_nonneg (|d| - 2*r), sq_abs d]

/-- The integrable vertical derivative is controlled by its quadratic bulk
energy and the strip area, here bounded by one. -/
theorem AdmissiblePair.stripVerticalL1_young (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {r : ℝ} (hr : 0<r) :
    P.stripVerticalL1 J ≤ ENNReal.ofReal r + ENNReal.ofReal (1/(4*r)) * P.stripVerticalL2 J := by
  have hr₀ : 0 ≤ (1:ℝ)/(4*r) := by positivity
  unfold AdmissiblePair.stripVerticalL1 AdmissiblePair.stripVerticalL2
  calc
    _ ≤ ∫⁻ z in stripRegion J, ENNReal.ofReal r + ENNReal.ofReal (1/(4*r))*ENNReal.ofReal ((P.verticalDerivative z)^2) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal |P.verticalDerivative z| ≤
        ENNReal.ofReal r + ENNReal.ofReal (1/(4*r))*ENNReal.ofReal ((P.verticalDerivative z)^2)
      rw [← ENNReal.ofReal_mul hr₀,← ENNReal.ofReal_add hr.le (mul_nonneg hr₀ (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (abs_le_young _ hr)
    _ = ENNReal.ofReal r * volume (stripRegion J) + ENNReal.ofReal (1/(4*r)) *
      ∫⁻ z in stripRegion J, ENNReal.ofReal ((P.verticalDerivative z)^2) := by
      rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      simpa only [mul_one] using mul_le_mul_right (volume_strip_le_one hJ hJsq) (ENNReal.ofReal r)

set_option maxHeartbeats 650000 in
private theorem AdmissiblePair.strip_transport_budget_parametric (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {M μ C δ r : ℝ}
    (hM : 0 ≤ M) (hμ : 0 < μ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hr : 0<r)
    (hB : ∀ z ∈ stripRegion J \ P.cracks.cut, |P.fit z| ≤ M)
    (hI : IntegrableOn P.verticalDerivative (stripRegion J) volume)
    (hV : P.stripVerticalL2 J ≤ ENNReal.ofReal δ)
    (hT : P.cracks.patchTilt (stripRegion J) 1 ≤ ENNReal.ofReal (μ*δ/2))
    (hL : μH[1] (stripRegion J ∩ P.cracks.cut) ≤ ENNReal.ofReal (C*μ)) :
    ∀ᵐ y₀ ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
      (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)|) ≤
        ENNReal.ofReal ((r + (1/(4*r))*δ) + (2*M)*(r*(C*μ) + (1/(2*r))*(μ*δ/2))) := by
  have hVert : P.stripVerticalL1 J ≤ ENNReal.ofReal (r + (1/(4*r))*δ) := by
    apply (P.stripVerticalL1_young hJ hJsq hr).trans
    rw [ENNReal.ofReal_add hr.le (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ (1:ℝ)/(4*r))]
    exact add_le_add le_rfl (mul_le_mul_right hV _)
  have hTilt : ENNReal.ofReal r * μH[1] (stripRegion J ∩ P.cracks.cut) +
       ENNReal.ofReal (1/(2*r)) * P.cracks.patchTilt (stripRegion J) 1 ≤
       ENNReal.ofReal (r*(C*μ) + (1/(2*r))*(μ*δ/2)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hr.le,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1:ℝ)/(2*r))]
    exact add_le_add (mul_le_mul_right hL _) (mul_le_mul_right hT _)
  filter_upwards [P.strip_transport_ae hJ hJsq hM hr hB hI] with y₀ hy₀
  filter_upwards [hy₀] with y₁ h
  apply h.trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 2*M)]
  exact add_le_add hVert (mul_le_mul_right hTilt _)

set_option maxHeartbeats 750000 in
/-- The quantitative slice-transport estimate from the paper's strip
energy budget, including zero excess. The one-dimensional reference lower
bound is a separate premise, as is the bound on the original fit. -/
theorem AdmissiblePair.strip_transport_budget (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {μ e δ M C : ℝ}
    (hμ : 0 < μ) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    {g : Plane → ℝ} (hg : Measurable g)
    (hB : ∀ z ∈ stripRegion J \ P.cracks.cut, |P.fit z| ≤ M)
    (hS : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), ENNReal.ofReal e ≤ P.horizontalSliceEnergy J μ (2/μ) g y)
    (hE : P.stripEnergy J μ (2/μ) g ≤ ENNReal.ofReal (e+δ))
    (hCap : P.stripEnergy J μ (2/μ) g ≤ ENNReal.ofReal (2*C)) :
    ∀ᵐ y₀ ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
      (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)|) ≤
        ENNReal.ofReal ((5/4 + 2*M*μ*(C+1/4))*Real.sqrt δ) := by
  obtain ⟨hV,hT⟩ := P.strip_excess_bounds hJ hJsq hμ he hδ hg hS hE
  have hL := P.strip_length_budget J hμ hC g hCap
  have hI := P.strip_vertical_integrable hJ hJsq hg (hE.trans_lt ENNReal.ofReal_lt_top)
  let F (y₀ y₁ : ℝ) := ∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)|
  let w : Measure ℝ := volume.restrict (Ioo 0 1)
  have hstep (r : ℝ) (hr : 0<r) : ∀ᵐ y₀ ∂w, ∀ᵐ y₁ ∂w,
    F y₀ y₁ ≤ ENNReal.ofReal ((r + (1/(4*r))*δ) + (2*M)*(r*(C*μ) + (1/(2*r))*(μ*δ/2))) :=
    P.strip_transport_budget_parametric hJ hJsq hM hμ hC hδ hr hB hI hV hT hL
  rcases lt_or_eq_of_le hδ with hδ'|hδ₀
  · let r := Real.sqrt δ
    have hr : 0 < r := Real.sqrt_pos_of_pos hδ'
    have hs : r^2 = δ := Real.sq_sqrt hδ
    have heq : (r + (1/(4*r))*δ) + (2*M)*(r*(C*μ) + (1/(2*r))*(μ*δ/2)) =
        (5/4 + 2*M*μ*(C+1/4))*r := by
      rw [← hs]
      field_simp [hr.ne']
      ring
    simpa only [heq] using hstep r hr
  · subst δ
    let r (n : ℕ) := 1/((n:ℝ)+1)
    let A : ℝ := 1 + 2*M*C*μ
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hn (n : ℕ) : ∀ᵐ y₀ ∂w, ∀ᵐ y₁ ∂w, F y₀ y₁ ≤ ENNReal.ofReal (A*r n) := by
      have h := hstep (r n) (hr n)
      have heq : (r n + (1/(4*r n))*0) + (2*M)*(r n*(C*μ) + (1/(2*r n))*(μ*0/2)) = A*r n := by
        dsimp [A]
        ring
      simpa only [heq] using h
    have ha : ∀ᵐ y₀ ∂w, ∀ n : ℕ, ∀ᵐ y₁ ∂w, F y₀ y₁ ≤ ENNReal.ofReal (A*r n) := ae_all_iff.mpr hn
    filter_upwards [ha] with y₀ hy₀
    have hb : ∀ᵐ y₁ ∂w, ∀ n : ℕ, F y₀ y₁ ≤ ENNReal.ofReal (A*r n) := ae_all_iff.mpr hy₀
    filter_upwards [hb] with y₁ hy₁
    have hR : Tendsto r atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (A*r n)) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.continuousAt (x := A*0)).tendsto.comp (hR.const_mul A)
      simpa only [Function.comp_apply,mul_zero,ENNReal.ofReal_zero] using h
    have hf : F y₀ y₁ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hy₁)
    simpa only [F,Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero] using hf

/-- The horizontal reference can be chosen from any full-measure set of
heights, with any strictly positive allowance above the mean upper budget. -/
theorem AdmissiblePair.exists_good_horizontal_slice (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {μ ν e δ κ : ℝ}
    (he : 0 ≤ e) (hδ : 0 ≤ δ) (hκ : δ < κ) {g : Plane → ℝ} (hg : Measurable g)
    (hE : P.stripEnergy J μ ν g ≤ ENNReal.ofReal (e+δ))
    {Good : ℝ → Prop} (hGood : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), Good y) :
    ∃ y ∈ Ioo (0:ℝ) 1, Good y ∧ P.horizontalSliceEnergy J μ ν g y ≤ ENNReal.ofReal (e+κ) := by
  by_contra! h
  have hLo : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), ENNReal.ofReal (e+κ) ≤ P.horizontalSliceEnergy J μ ν g y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hGood] with y hy hy'
    exact (h y hy hy').le
  have hSlice : ENNReal.ofReal (e+κ) ≤ ∫⁻ y in Ioo (0:ℝ) 1, P.horizontalSliceEnergy J μ ν g y := by
    have hh := lintegral_mono_ae hLo
    simpa [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo] using hh
  have hU : ENNReal.ofReal (e+κ) ≤ ENNReal.ofReal (e+δ) := calc
    _ ≤ ∫⁻ y in Ioo (0:ℝ) 1, P.horizontalSliceEnergy J μ ν g y := hSlice
    _ ≤ P.stripEnergy J μ ν g := by
      rw [P.stripEnergy_split hJ hJsq μ ν hg]
      exact le_self_add.trans le_self_add
    _ ≤ _ := hE
  have hlt : ENNReal.ofReal (e+δ) < ENNReal.ofReal (e+κ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith only [he,hδ,hκ])).mpr (by linarith only [hκ])
  exact (not_lt_of_ge hU) hlt

set_option maxHeartbeats 750000 in
/-- The low-energy height can be chosen with a genuine finite cut list and
with the checked transport estimate to almost every other height. -/
theorem AdmissiblePair.exists_transport_reference (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {μ e δ κ M C : ℝ}
    (hμ : 0<μ) (he : 0≤e) (hδ : 0≤δ) (hκ : δ<κ) (hM : 0≤M) (hC : 0≤C)
    {g : Plane → ℝ} (hg : Measurable g)
    (hB : ∀ z ∈ stripRegion J \ P.cracks.cut, |P.fit z| ≤ M)
    (hS : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), ENNReal.ofReal e ≤ P.horizontalSliceEnergy J μ (2/μ) g y)
    (hE : P.stripEnergy J μ (2/μ) g ≤ ENNReal.ofReal (e+δ))
    (hCap : P.stripEnergy J μ (2/μ) g ≤ ENNReal.ofReal (2*C)) :
    ∃ y₀ ∈ Ioo (0:ℝ) 1, (P.cracks.cut ∩ (coordCLM 1) ⁻¹' {y₀}).Finite ∧
      P.horizontalSliceEnergy J μ (2/μ) g y₀ ≤ ENNReal.ofReal (e+κ) ∧
      ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
        (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁)-P.fit (point x y₀)|) ≤
          ENNReal.ofReal ((5/4 + 2*M*μ*(C+1/4))*Real.sqrt δ) := by
  have hf : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), (P.cracks.cut ∩ (coordCLM 1) ⁻¹' {y}).Finite :=
    ae_restrict_of_ae (P.cracks.ae_finite_sections 1)
  have ht := P.strip_transport_budget hJ hJsq hμ he hδ hM hC hg hB hS hE hCap
  obtain ⟨y,hy,⟨hyf,hyt⟩,he'⟩ := P.exists_good_horizontal_slice hJ hJsq he hδ hκ hg hE (hf.and ht)
  exact ⟨y,hy,hyf,he',hyt⟩

#print axioms AdmissiblePair.strip_excess_bounds
#print axioms AdmissiblePair.strip_length_budget
#print axioms AdmissiblePair.strip_transport_budget
#print axioms AdmissiblePair.exists_transport_reference

end
end MumfordShah
