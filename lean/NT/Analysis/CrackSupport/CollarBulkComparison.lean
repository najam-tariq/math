import NT.Analysis.CrackSupport.PlanarCollar

open Set Filter MeasureTheory
open scoped Topology Interval ENNReal

namespace MumfordShah
noncomputable section

def AdmissiblePair.maskedBulk (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) (z : Plane) : ℝ≥0∞ :=
  P.horizontalBulk μ g z + ENNReal.ofReal ((P.verticalDerivative z)^2)

def AdmissiblePair.originalBulkDensity (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) (z : Plane) : ℝ :=
  (P.horizontalDerivative z)^2+(P.verticalDerivative z)^2+μ^2*(P.fit z-g z)^2

theorem AdmissiblePair.originalBulkDensity_nonneg (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) (z : Plane) :
    0 ≤ P.originalBulkDensity μ g z := by unfold AdmissiblePair.originalBulkDensity; positivity

theorem AdmissiblePair.maskedBulk_measurable (P : AdmissiblePair) (μ : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    Measurable (P.maskedBulk μ g) :=
  (P.horizontalBulk_measurable μ hg).add (P.verticalDerivative_measurable.pow_const 2).ennreal_ofReal

theorem AdmissiblePair.maskedBulk_eq_intact (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) {z : Plane}
    (hz : z ∈ unitSquare \ P.cracks.cut) :
    P.maskedBulk μ g z = ENNReal.ofReal (P.originalBulkDensity μ g z) := by
  have hud := P.horizontalBulk_ne_top μ g z
  have h := P.horizontalBulk_toReal_intact μ hz g
  rw [AdmissiblePair.maskedBulk,← ENNReal.ofReal_toReal hud,h,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold AdmissiblePair.originalBulkDensity
  ring

theorem AdmissiblePair.maskedBulk_zero_off_intact (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) {z : Plane}
    (hz : z ∉ unitSquare \ P.cracks.cut) : P.maskedBulk μ g z=0 := by
  simp [AdmissiblePair.maskedBulk,AdmissiblePair.horizontalBulk,AdmissiblePair.horizontalDerivative,
    AdmissiblePair.verticalDerivative,indicator_of_notMem hz]

theorem AdmissiblePair.stripEnergy_eq_maskedBulk (P : AdmissiblePair) {J : Set ℝ}
    (hJ : J ⊆ Ioo 0 1) (μ ν : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    P.stripEnergy J μ ν g = (∫⁻ z in stripRegion J, P.maskedBulk μ g z) +
      ENNReal.ofReal ν * μH[1] (stripRegion J ∩ P.cracks.cut) := by
  unfold AdmissiblePair.stripEnergy AdmissiblePair.maskedBulk
  rw [P.strip_bulk_split hJ μ hg,lintegral_add_left (P.horizontalBulk_measurable μ hg)]
  rfl

theorem stripRegion_unit : stripRegion (Ioo (0:ℝ) 1) = unitSquare := rfl

theorem AdmissiblePair.energy_eq_full_strip (P : AdmissiblePair) (μ ν : ℝ) (g : Plane → ℝ) :
    energy μ ν g P = P.stripEnergy (Ioo (0:ℝ) 1) μ ν g := by
  have h : P.cracks.cut ⊆ unitSquare := inter_subset_left
  unfold energy AdmissiblePair.stripEnergy
  rw [stripRegion_unit,inter_eq_right.mpr h]

/-- Outside both collars the actual energy density is unchanged, including
at their boundary coordinates where the multiplier derivative is zero. -/
theorem AdmissiblePair.siteCutoff_maskedBulk_off (P : AdmissiblePair) (j : ℕ) (μ : ℝ)
    (g : Plane → ℝ) (x y : ℝ)
    (hx : ∀ side, 2*radius j ≤ |x-siteSeam j side|) :
    (P.siteCutoff j).maskedBulk μ g (point x y)=P.maskedBulk μ g (point x y) := by
  by_cases hz : point x y ∈ unitSquare \ P.cracks.cut
  · obtain ⟨hχ,hq⟩ := siteMultiplier_off_collars hx
    rw [(P.siteCutoff j).maskedBulk_eq_intact μ g hz,P.maskedBulk_eq_intact μ g hz]
    unfold AdmissiblePair.originalBulkDensity
    rw [P.siteCutoff_fit_point,P.siteCutoff_horizontal j hz,P.siteCutoff_vertical j hz,hχ,hq]
    congr 1
    ring
  · rw [(P.siteCutoff j).maskedBulk_zero_off_intact μ g hz,P.maskedBulk_zero_off_intact μ g hz]

theorem siteMultiplierSlope_continuous (j : ℕ) : Continuous (siteMultiplierSlope j) := by
  have hrs : Continuous collarRampSlope := collarRampSlope_continuous
  have hr : Continuous collarRamp :=
    continuous_iff_continuousAt.mpr fun x => (collarRamp_derivative x).continuousAt
  have hy : Continuous yPatch.f := yPatch.smooth.continuous
  have hd : Continuous (deriv yPatch.f) := yPatch.smooth.continuous_deriv (by simp)
  have hχ (b : Bool) : Continuous (collarMultiplier j b) :=
    continuous_iff_continuousAt.mpr fun x => (screenedMultiplier_hasDerivAt (radius_pos j) (siteMu j) (siteSeam j b) x).continuousAt
  have hq (b : Bool) : Continuous (collarMultiplierSlope j b) := by
    unfold collarMultiplierSlope screenedMultiplierSlope collarExp
    dsimp only
    fun_prop (disch := positivity)
  unfold siteMultiplierSlope
  exact ((hq false).mul (hχ true)).add ((hχ false).mul (hq true))

def siteCutoffError (C : ℝ) (j : ℕ) : ℝ :=
  49*directCollarError C (dyadicScale (j+1))

theorem siteCutoffError_nonneg (C : ℝ) (j : ℕ) : 0 ≤ siteCutoffError C j := by
  unfold siteCutoffError directCollarError
  positivity

theorem siteCutoffError_div_gap (C : ℝ) :
    Tendsto (fun j : ℕ => siteCutoffError C j/siteGap j) atTop (𝓝 0) := by
  have h := (directCollar_error_small C).const_mul (49:ℝ)
  rw [mul_zero] at h
  have hScale := dyadicScale_diverges.comp (tendsto_add_atTop_nat 1)
  apply (h.comp hScale).congr
  intro j
  change 49*(directCollarError C (dyadicScale (j+1))/gap (dyadicScale (j+1))) = _
  unfold siteCutoffError siteGap
  ring

def AdmissiblePair.collarDelta (P : AdmissiblePair) (j : ℕ) (y x : ℝ) : ℝ :=
  (P.siteCutoff j).fit (point x y)-P.fit (point x y)

def AdmissiblePair.collarFlux (P : AdmissiblePair) (j : ℕ) (y x : ℝ) : ℝ :=
  (P.siteCutoff j).horizontalDerivative (point x y)-P.horizontalDerivative (point x y)

theorem AdmissiblePair.collarDelta_hasDerivAt (P : AdmissiblePair) (j : ℕ)
    {x y : ℝ} (hx : point x y ∈ unitSquare \ P.cracks.cut) :
    HasDerivAt (P.collarDelta j y) (P.collarFlux j y x) x :=
  ((P.siteCutoff j).horizontal_fit_hasDerivAt hx).sub (P.horizontal_fit_hasDerivAt hx)

/-- The screened estimate after expanding the actual affine gradient.
The one signed term is the horizontal derivative of the change in fit. -/
theorem AdmissiblePair.siteCutoff_collar_pointwise (P : AdmissiblePair) (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ t : ℝ, |deriv yPatch.f t|≤C)
    {right : Bool} {x y : ℝ} (hx : x ∈ siteCollar j right)
    (hz : point x y ∈ unitSquare \ P.cracks.cut) {g : Plane → ℝ}
    (hg : g (point x y)=baseDatum x) (hB : |P.fit (point x y)|≤5) :
    (P.siteCutoff j).originalBulkDensity (siteMu j) g (point x y) ≤
      P.originalBulkDensity (siteMu j) g (point x y) + siteCutoffError C j +
        (2*collarGrade j)*P.collarFlux j y x := by
  let μ := siteMu j
  let r := radius j
  let χ := siteMultiplier j x
  let dχ := siteMultiplierSlope j x
  let s := collarGrade j
  let u := P.fit (point x y)-baseDatum x
  let p := P.horizontalDerivative (point x y)
  let q := P.verticalDerivative (point x y)
  let D := directCollarError C (dyadicScale (j+1))
  have hμ := siteMu_pos j
  have hr := radius_pos j
  have hGb := baseDatum_bounded_in_unit (Ioo_subset_Icc_self hz.1.1)
  change |baseDatum x|≤2 at hGb
  have hU : |u|≤7 := by
    have h := abs_sub_le (P.fit (point x y)) 0 (baseDatum x)
    rw [sub_zero,zero_sub,abs_neg] at h
    exact h.trans (by linarith only [hGb,hB])
  have hU2 : u^2≤49 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hU 2
    norm_num [sq_abs] at h ⊢
    exact h
  have he : Real.exp (-(μ*r/2))*(μ+2*(C/r))^2 = D := by
    dsimp [μ,r,D,siteMu]
    rw [radius_eq]
    exact directCollarError_scale C (by unfold dyadicScale; positivity)
  have hD : 0≤D := by dsimp only [D,directCollarError]; positivity
  have hE := screenedMultiplier_local_energy hμ hr hC hC' (siteSeam j right) x (p-s) q u
  dsimp only at hE
  rw [he] at hE
  obtain ⟨hχ,hχ'⟩ := siteMultiplier_on_collar hx
  change χ=screenedMultiplier μ r (siteSeam j right) x at hχ
  change dχ=screenedMultiplierSlope μ r (siteSeam j right) x at hχ'
  rw [← hχ,← hχ'] at hE
  have hs : slope x=s := (siteCollar_affine_data hx y).1
  have hX : (P.siteCutoff j).horizontalDerivative (point x y)=s+(dχ*u+χ*(p-s)) := by
    rw [P.siteCutoff_horizontal j hz,hs]
  have hY := P.siteCutoff_vertical j hz
  have hU' : (P.siteCutoff j).fit (point x y)-g (point x y)=χ*u := by
    rw [P.siteCutoff_fit_point,hg]
    dsimp only [χ,u]
    ring
  have hErr := mul_le_mul_of_nonneg_left hU2 hD
  have h1 : P.collarFlux j y x=s+(dχ*u+χ*(p-s))-p := by rw [AdmissiblePair.collarFlux,hX]
  unfold AdmissiblePair.originalBulkDensity
  rw [hX,hY,hU',h1,hg]
  change (s+(dχ*u+χ*(p-s)))^2+(χ*q)^2+μ^2*(χ*u)^2 ≤
    p^2+q^2+μ^2*u^2+49*D+(2*s)*(s+(dχ*u+χ*(p-s))-p)
  nlinarith only [hE,hErr]

#print axioms AdmissiblePair.stripEnergy_eq_maskedBulk
#print axioms AdmissiblePair.siteCutoff_collar_pointwise
#print axioms siteCutoffError_div_gap

end
end MumfordShah
