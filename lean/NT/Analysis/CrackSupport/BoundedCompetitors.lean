import NT.Analysis.CrackSupport.PlanarNotchGap

open Set Real MeasureTheory Filter
open scoped ENNReal Interval

namespace MumfordShah
noncomputable section

/-- A differentiable scalar saturation: its derivative is one on the
datum range and decays to zero within unit distance outside that range.
The integral construction avoids introducing corners in the actual fit. -/
def saturationSlope (B x : ℝ) : ℝ :=
  smoothTransition (B+1-x)*smoothTransition (B+1+x)

def saturation (B x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, saturationSlope B t

theorem saturationSlope_continuous (B : ℝ) : Continuous (saturationSlope B) := by
  unfold saturationSlope
  exact ((smoothTransition.contDiff (n := 0)).continuous.comp (continuous_const.sub continuous_id)).mul
    ((smoothTransition.contDiff (n := 0)).continuous.comp (continuous_const.add continuous_id))

theorem saturationSlope_bounds (B x : ℝ) : 0≤ saturationSlope B x ∧ saturationSlope B x≤1 := by
  unfold saturationSlope
  exact ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem saturation_hasDerivAt (B x : ℝ) : HasDerivAt (saturation B) (saturationSlope B x) x :=
  intervalIntegral.integral_hasDerivAt_right ((saturationSlope_continuous B).intervalIntegrable _ _)
    (saturationSlope_continuous B).stronglyMeasurable.stronglyMeasurableAtFilter
    (saturationSlope_continuous B).continuousAt

theorem saturation_eq_of_mem {B x : ℝ} (hB : 0≤B) (hx : x ∈ Icc (-B) B) :
    saturation B x=x := by
  have he : EqOn (saturationSlope B) (fun _ => (1:ℝ)) (uIcc 0 x) := by
    intro t ht
    have hm := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-B) B from ⟨neg_nonpos.mpr hB,hB⟩) hx ht
    unfold saturationSlope
    rw [smoothTransition.one_of_one_le (by linarith only [hm.2]),
      smoothTransition.one_of_one_le (by linarith only [hm.1]),one_mul]
  rw [saturation,intervalIntegral.integral_congr he,intervalIntegral.integral_const]
  simp

theorem saturation_contracts (B x y : ℝ) : |saturation B x-saturation B y|≤|x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (saturation_hasDerivAt B t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_of_nonneg (saturationSlope_bounds B t).1]; exact (saturationSlope_bounds B t).2)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem saturation_bounded {B : ℝ} (hB : 0≤B) (x : ℝ) : |saturation B x|≤B+1 := by
  let R := B+1
  have hR : 0≤R := by dsimp [R]; linarith only [hB]
  have h0 : saturation B 0=0 := intervalIntegral.integral_same
  have hC (t : ℝ) : |saturation B t|≤|t| := by
    have h := saturation_contracts B t 0
    rwa [h0,sub_zero,sub_zero] at h
  by_cases hl : x < -R
  · have he : EqOn (saturationSlope B) (fun _ => (0:ℝ)) (uIcc (-R) x) := by
      rw [uIcc_of_ge hl.le]
      intro t ht
      unfold saturationSlope
      have h : B+1+t≤0 := by have hh : t≤-R := ht.2; dsimp [R] at hh; linarith only [hh]
      rw [smoothTransition.zero_of_nonpos h,mul_zero]
    have hI := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((saturationSlope_continuous B).intervalIntegrable 0 (-R))
      ((saturationSlope_continuous B).intervalIntegrable (-R) x)
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero,add_zero] at hI
    change saturation B (-R)=saturation B x at hI
    rw [← hI]
    exact (hC (-R)).trans_eq (by rw [abs_neg,abs_of_nonneg hR])
  by_cases hr : R < x
  · have he : EqOn (saturationSlope B) (fun _ => (0:ℝ)) (uIcc R x) := by
      rw [uIcc_of_le hr.le]
      intro t ht
      unfold saturationSlope
      have h : B+1-t≤0 := by have hh : R≤t := ht.1; dsimp [R] at hh; linarith only [hh]
      rw [smoothTransition.zero_of_nonpos h,zero_mul]
    have hI := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((saturationSlope_continuous B).intervalIntegrable 0 R)
      ((saturationSlope_continuous B).intervalIntegrable R x)
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero,add_zero] at hI
    change saturation B R=saturation B x at hI
    rw [← hI]
    exact (hC R).trans_eq (abs_of_nonneg hR)
  exact (hC x).trans (abs_le.mpr ⟨not_lt.mp hl,not_lt.mp hr⟩)

theorem baseDatum_bounded_in_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |baseDatum x|≤2 := by
  have hLow : 0≤baseDatum x := intervalIntegral.integral_nonneg_of_forall hx.1
    (fun t => (baseDatum_slope_bounds t).1.le)
  have hHi := intervalIntegral.integral_mono_on (μ := volume) hx.1
    (slope_continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun t _ => (baseDatum_slope_bounds t).2.le)
  rw [← baseDatum,intervalIntegral.integral_const,smul_eq_mul] at hHi
  rw [abs_of_nonneg hLow]
  linarith only [hHi,hx.2]

theorem notchTerm_bounded_in_unit (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    |notchTerm j x y|≤1 := by
  let X := (x-center j)/radius j
  let Y := (y-1/2)/siteH j
  have hEta : siteEta j≤1 := (eta_le_center j).trans (by linarith only [center_le j])
  have hD : |x-center j|≤1 := abs_le.mpr
    ⟨by linarith only [hx.1,center_le j],by linarith only [hx.2,center_pos j]⟩
  have h0 : siteEta j*|x-center j|≤1 := mul_le_one₀ hEta (abs_nonneg _) hD
  have h1 : siteEta j*|x-center j| *xPatch.f X≤1 :=
    mul_le_one₀ h0 (xPatch.nonneg X) (xPatch.leOne X)
  have h2 : siteEta j*|x-center j| *xPatch.f X*yPatch.f Y≤1 :=
    mul_le_one₀ h1 (yPatch.nonneg Y) (yPatch.leOne Y)
  change |siteEta j*(x-center j)*xPatch.f X*yPatch.f Y|≤1
  simpa only [abs_mul,abs_of_nonneg (eta_pos j).le,
    abs_of_nonneg (xPatch.nonneg X),abs_of_nonneg (yPatch.nonneg Y)] using h2

theorem fixedImage_bounded_in_square {z : Plane} (hz : z ∈ unitSquare) :
    |fixedImage z|≤4 := by
  obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
  have hx : x ∈ Ioo (0:ℝ) 1 := hz.1
  have hB := baseDatum_bounded_in_unit (Ioo_subset_Icc_self hx)
  change |datum x y|≤4
  by_cases h : ∃ j, InHalo j x
  · obtain ⟨j,hj⟩ := h
    rw [local_datum hj y]
    have hN := notchTerm_bounded_in_unit j (Ioo_subset_Icc_self hx) y
    have he := abs_add_le (baseDatum x) (-(2*notchTerm j x y))
    rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    linarith only [he,hB,hN]
  · have h0 (i : ℕ) : notchTerm i x y=0 := by
      have hx' := outside_coordinate (fun hi => h ⟨i,hi⟩)
      rw [notchTerm,xPatch.zero _ ((by norm_num : (3:ℝ)≤14).trans hx'),mul_zero,zero_mul]
    rw [datum,tsum_congr h0,tsum_zero,mul_zero,sub_zero]
    linarith only [hB]

/-- Apply the same value map to a real admissible pair, preserving its
literal crack system. It remains differentiable on the intact open set. -/
def AdmissiblePair.saturated (P : AdmissiblePair) (B : ℝ) : AdmissiblePair where
  cracks := P.cracks
  fit z := saturation B (P.fit z)
  differentiable z hz :=
    (saturation_hasDerivAt B (P.fit z)).differentiableAt.comp_differentiableWithinAt z (P.differentiable z hz)

theorem AdmissiblePair.saturated_horizontal (P : AdmissiblePair) (B : ℝ)
    {x y : ℝ} (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    (P.saturated B).horizontalDerivative (point x y) =
      saturationSlope B (P.fit (point x y))*P.horizontalDerivative (point x y) := by
  have h := (saturation_hasDerivAt B (P.fit (point x y))).comp x (P.horizontal_fit_hasDerivAt hz)
  exact ((P.saturated B).horizontal_fit_hasDerivAt hz).unique h

theorem AdmissiblePair.saturated_vertical (P : AdmissiblePair) (B : ℝ)
    {x y : ℝ} (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    (P.saturated B).verticalDerivative (point x y) =
      saturationSlope B (P.fit (point x y))*P.verticalDerivative (point x y) := by
  have h := (saturation_hasDerivAt B (P.fit (point x y))).comp y (P.vertical_fit_hasDerivAt hz)
  exact ((P.saturated B).vertical_fit_hasDerivAt hz).unique h

theorem AdmissiblePair.saturated_dirichlet_le (P : AdmissiblePair) (B : ℝ)
    {z : Plane} (hz : z ∈ unitSquare \ P.cracks.cut) :
    dirichletDensity (P.saturated B).fit z ≤ dirichletDensity P.fit z := by
  obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
  rw [pointEquiv_apply] at hz ⊢
  rw [(P.saturated B).dirichletDensity_eq_components hz,P.dirichletDensity_eq_components hz,
    P.saturated_horizontal B hz,P.saturated_vertical B hz]
  obtain ⟨h0,h1⟩ := saturationSlope_bounds B (P.fit (point x y))
  have h (v : ℝ) : (saturationSlope B (P.fit (point x y))*v)^2≤v^2 := by
    rw [mul_pow]
    have hS := pow_le_pow_left₀ h0 h1 2
    simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right hS (sq_nonneg v)
  exact add_le_add (h _) (h _)

/-- One fixed absolute value bound suffices for the original global
minimization problem, using a differentiable map that never increases
either Dirichlet or fidelity energy and leaves the crack set unchanged. -/
theorem AdmissiblePair.saturated_fixedImage_competitor (P : AdmissiblePair) (μ ν : ℝ) :
    (∀ z, |(P.saturated 4).fit z|≤5) ∧
      energy μ ν fixedImage (P.saturated 4) ≤ energy μ ν fixedImage P := by
  refine ⟨fun z => ?_,?_⟩
  · change |saturation 4 (P.fit z)| ≤ 5
    simpa only [show (4:ℝ)+1=5 by norm_num] using saturation_bounded (B := 4) (by norm_num) (P.fit z)
  unfold energy
  refine add_le_add ?_ le_rfl
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem P.isOpen_intact.measurableSet] with z hz
  have hI := fixedImage_bounded_in_square hz.1
  have hFix : saturation 4 (fixedImage z)=fixedImage z :=
    saturation_eq_of_mem (by norm_num) (abs_le.mp hI)
  have h := saturation_contracts 4 (P.fit z) (fixedImage z)
  rw [hFix] at h
  have hd : ((P.saturated 4).fit z-fixedImage z)^2≤(P.fit z-fixedImage z)^2 := by
    rw [← sq_abs ((P.saturated 4).fit z-fixedImage z),← sq_abs (P.fit z-fixedImage z)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact ENNReal.ofReal_le_ofReal (add_le_add (P.saturated_dirichlet_le 4 hz)
    (mul_le_mul_of_nonneg_left hd (sq_nonneg μ)))

def BoundedPlanarFit (P : AdmissiblePair) : Prop := ∀ z, |P.fit z|≤5

/-- The unrestricted infimum is unchanged by a uniform bound on the
actual fit, with no change to the finite-arc competitor model. -/
theorem fixedImage_infimum_eq_bounded (μ ν : ℝ) :
    (⨅ P : AdmissiblePair, energy μ ν fixedImage P) =
      ⨅ P : {P : AdmissiblePair // BoundedPlanarFit P}, energy μ ν fixedImage P := by
  apply le_antisymm
  · exact le_iInf fun P => iInf_le _ P.val
  · apply le_iInf
    intro P
    obtain ⟨hB,hE⟩ := P.saturated_fixedImage_competitor μ ν
    exact (iInf_le (fun Q : {Q : AdmissiblePair // BoundedPlanarFit Q} => energy μ ν fixedImage Q.val)
      ⟨P.saturated 4,hB⟩).trans hE

/-- The same reduction holds in the original supported subclass, because
the scalar saturation preserves the literal crack set. -/
theorem fixedImage_supported_infimum_eq_bounded (μ ν : ℝ) :
    (⨅ P : {P : AdmissiblePair // SupportedIncludingEquality fixedImage 1 P}, energy μ ν fixedImage P) =
      ⨅ P : {P : AdmissiblePair // SupportedIncludingEquality fixedImage 1 P ∧ BoundedPlanarFit P},
        energy μ ν fixedImage P := by
  apply le_antisymm
  · apply le_iInf
    intro P
    exact iInf_le (fun Q : {Q : AdmissiblePair // SupportedIncludingEquality fixedImage 1 Q} =>
      energy μ ν fixedImage Q.val) ⟨P.val,P.property.1⟩
  · apply le_iInf
    intro P
    obtain ⟨hB,hE⟩ := P.val.saturated_fixedImage_competitor μ ν
    exact (iInf_le (fun Q : {Q : AdmissiblePair // SupportedIncludingEquality fixedImage 1 Q ∧ BoundedPlanarFit Q} =>
      energy μ ν fixedImage Q.val) ⟨P.val.saturated 4,P.property,hB⟩).trans hE

#print axioms fixedImage_infimum_eq_bounded
#print axioms fixedImage_supported_infimum_eq_bounded
#print axioms saturation_bounded
#print axioms fixedImage_bounded_in_square
#print axioms AdmissiblePair.saturated_fixedImage_competitor

end
end MumfordShah
