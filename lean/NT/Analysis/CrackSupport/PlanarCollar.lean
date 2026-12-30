import NT.Analysis.CrackSupport.ExtrusionBound
import NT.Analysis.CrackSupport.ScreenedCutoffProfile

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MumfordShah
noncomputable section

def siteSeam (j : ℕ) (right : Bool) : ℝ :=
  if right then testRight j else testLeft j

def siteCollar (j : ℕ) (right : Bool) : Set ℝ :=
  Icc (siteSeam j right-2*radius j) (siteSeam j right+2*radius j)

def collarGrade (j : ℕ) : ℝ := 1-siteEta j^3

theorem siteCollar_buffer {j : ℕ} {right : Bool} {x : ℝ} (hx : x ∈ siteCollar j right) :
    4*radius j < |x-center j| ∧ |x-center j| < 12*radius j := by
  let a := siteSeam j right
  have hr := radius_pos j
  have hs : |a-center j|=8*radius j := by
    cases right with
    | false =>
      change |testLeft j-center j|=_
      unfold testLeft
      rw [show center j-8*radius j-center j=-(8*radius j) by ring,abs_neg,abs_of_nonneg (by positivity)]
    | true =>
      change |testRight j-center j|=_
      unfold testRight
      rw [show center j+8*radius j-center j=8*radius j by ring,abs_of_nonneg (by positivity)]
  have hX : |x-a|≤2*radius j := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hU := abs_sub_le x a (center j)
  have hL := abs_sub_le a x (center j)
  rw [abs_sub_comm a x,hs] at hL
  exact ⟨by linarith only [hL,hX,hr],by linarith only [hU,hX,hs,hr]⟩

theorem siteCollar_in_unit {j : ℕ} {right : Bool} {x : ℝ} (hx : x ∈ siteCollar j right) :
    x ∈ Ioo (0:ℝ) 1 := by
  have h := (siteCollar_buffer hx).2
  exact halo_inside_square j (show InHalo j x from h.trans (by linarith only [radius_pos j]))

theorem siteCollar_affine_data {j : ℕ} {right : Bool} {x : ℝ} (hx : x ∈ siteCollar j right) (y : ℝ) :
    slope x=collarGrade j ∧ fixedImage (point x y)=baseDatum x := by
  obtain ⟨h1,h2⟩ := siteCollar_buffer hx
  have hr := radius_pos j
  have hh : InHalo j x := h2.trans (by linarith only [hr])
  have hR : 4< |(x-center j)/radius j| ∧ |(x-center j)/radius j|<12 := by
    rw [abs_div,abs_of_pos hr,lt_div_iff₀ hr,div_lt_iff₀ hr]
    exact ⟨h1,h2⟩
  constructor
  · rw [local_slope hh,slopeTerm,bump.zero _ (by linarith only [hR.1]),
      halo.one _ (by linarith only [hR.2])]
    unfold collarGrade
    ring
  · change datum x y = baseDatum x
    rw [local_datum hh,notchTerm,xPatch.zero _ (by linarith only [hR.1]),
      mul_zero,zero_mul,mul_zero,sub_zero]

theorem AdmissiblePair.intact_on_supported_collar (P : AdmissiblePair)
    (hP : SupportedIncludingEquality fixedImage 1 P)
    {j : ℕ} {right : Bool} {x y : ℝ} (hx : x ∈ siteCollar j right) (hy : y ∈ Ioo 0 1) :
    point x y ∈ unitSquare \ P.cracks.cut :=
  ⟨⟨siteCollar_in_unit hx,hy⟩,supported_pair_avoids_notch_and_buffers hP j (Or.inr (siteCollar_buffer hx))⟩

def collarMultiplier (j : ℕ) (right : Bool) : ℝ → ℝ :=
  screenedMultiplier (siteMu j) (radius j) (siteSeam j right)

def collarMultiplierSlope (j : ℕ) (right : Bool) : ℝ → ℝ :=
  screenedMultiplierSlope (siteMu j) (radius j) (siteSeam j right)

def siteMultiplier (j : ℕ) (x : ℝ) : ℝ := collarMultiplier j false x * collarMultiplier j true x

def siteMultiplierSlope (j : ℕ) (x : ℝ) : ℝ :=
  collarMultiplierSlope j false x * collarMultiplier j true x +
    collarMultiplier j false x * collarMultiplierSlope j true x

theorem siteMultiplier_hasDerivAt (j : ℕ) (x : ℝ) :
    HasDerivAt (siteMultiplier j) (siteMultiplierSlope j x) x :=
  (screenedMultiplier_hasDerivAt (radius_pos j) (siteMu j) (siteSeam j false) x).mul
    (screenedMultiplier_hasDerivAt (radius_pos j) (siteMu j) (siteSeam j true) x)

theorem siteMultiplier_bounds (j : ℕ) (x : ℝ) :
    0≤ siteMultiplier j x ∧ siteMultiplier j x ≤ 1 := by
  have h (b : Bool) := screenedMultiplier_bounds (siteMu_pos j).le (radius_pos j).le (siteSeam j b) x
  exact ⟨mul_nonneg (h false).1 (h true).1,mul_le_one₀ (h false).2 (h true).1 (h true).2⟩

theorem collarMultiplier_off {j : ℕ} {right : Bool} {x : ℝ}
    (hx : 2*radius j ≤ |x-siteSeam j right|) :
    collarMultiplier j right x=1 ∧ collarMultiplierSlope j right x=0 := by
  have h : 2≤|(x-siteSeam j right)/radius j| := by
    rwa [abs_div,abs_of_pos (radius_pos j),le_div_iff₀ (radius_pos j)]
  refine ⟨screenedMultiplier_one_off_collar _ _ _ _ h,?_⟩
  dsimp only [collarMultiplierSlope,screenedMultiplierSlope]
  rw [yPatch.zero _ h,zero_mul,zero_mul]

theorem siteMultiplier_on_collar {j : ℕ} {right : Bool} {x : ℝ} (hx : x ∈ siteCollar j right) :
    siteMultiplier j x=collarMultiplier j right x ∧
      siteMultiplierSlope j x=collarMultiplierSlope j right x := by
  have hr := radius_pos j
  cases right with
  | false =>
    have hX : x≤testLeft j+2*radius j := hx.2
    have h : 2*radius j≤ -(x-testRight j) := by unfold testLeft at hX; unfold testRight; linarith only [hX,hr]
    have hC : 2*radius j ≤ |x-siteSeam j true| := h.trans (neg_le_abs _)
    obtain ⟨h1,h0⟩ := collarMultiplier_off hC
    exact ⟨by simp [siteMultiplier,h1],by simp [siteMultiplierSlope,h1,h0]⟩
  | true =>
    have hX : testRight j-2*radius j≤x := hx.1
    have h : 2*radius j≤x-testLeft j := by unfold testRight at hX; unfold testLeft; linarith only [hX,hr]
    have hC : 2*radius j ≤ |x-siteSeam j false| := h.trans (le_abs_self _)
    obtain ⟨h1,h0⟩ := collarMultiplier_off hC
    exact ⟨by simp [siteMultiplier,h1],by simp [siteMultiplierSlope,h1,h0]⟩

theorem siteMultiplier_off_collars {j : ℕ} {x : ℝ}
    (h : ∀ right, 2*radius j ≤ |x-siteSeam j right|) :
    siteMultiplier j x=1 ∧ siteMultiplierSlope j x=0 := by
  obtain ⟨hL,hL'⟩ := collarMultiplier_off (h false)
  obtain ⟨hR,hR'⟩ := collarMultiplier_off (h true)
  exact ⟨by simp [siteMultiplier,hL,hR],by simp [siteMultiplierSlope,hL,hR,hL',hR']⟩

theorem siteMultiplier_zero_near {j : ℕ} (right : Bool) {x : ℝ}
    (hx : |x-siteSeam j right|≤radius j/4) : siteMultiplier j x=0 := by
  have h : |(x-siteSeam j right)/radius j| ≤ 1/4 := by
    rw [abs_div,abs_of_pos (radius_pos j),div_le_iff₀ (radius_pos j)]
    linarith only [hx]
  have h0 : collarMultiplier j right x=0 :=
    screenedMultiplier_zero_near_seam _ _ _ _ h
  cases right <;> simp [siteMultiplier,h0]

/-- Apply the actual seam cutoff to a fit, preserving the original crack
system and its off-crack differentiability. -/
def AdmissiblePair.siteCutoff (P : AdmissiblePair) (j : ℕ) : AdmissiblePair where
  cracks := P.cracks
  fit z := stripBaseImage z + siteMultiplier j (coordCLM 0 z)*(P.fit z-stripBaseImage z)
  differentiable z hz := by
    have hχ : DifferentiableWithinAt ℝ (fun w : Plane => siteMultiplier j (coordCLM 0 w))
        (unitSquare \ P.cracks.cut) z :=
      ((siteMultiplier_hasDerivAt j (coordCLM 0 z)).differentiableAt.comp z
        (coordCLM 0).differentiableAt).differentiableWithinAt
    have hG : DifferentiableWithinAt ℝ stripBaseImage (unitSquare \ P.cracks.cut) z :=
      ((baseDatum_derivative (coordCLM 0 z)).differentiableAt.comp z
        (coordCLM 0).differentiableAt).differentiableWithinAt
    exact hG.add (hχ.mul ((P.differentiable z hz).sub hG))

theorem AdmissiblePair.siteCutoff_fit_point (P : AdmissiblePair) (j : ℕ) (x y : ℝ) :
    (P.siteCutoff j).fit (point x y) =
      baseDatum x+siteMultiplier j x*(P.fit (point x y)-baseDatum x) := rfl

theorem AdmissiblePair.siteCutoff_horizontal (P : AdmissiblePair) (j : ℕ) {x y : ℝ}
    (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    (P.siteCutoff j).horizontalDerivative (point x y) =
      slope x + (siteMultiplierSlope j x*(P.fit (point x y)-baseDatum x) +
        siteMultiplier j x*(P.horizontalDerivative (point x y)-slope x)) := by
  have h := (baseDatum_derivative x).add
    ((siteMultiplier_hasDerivAt j x).mul ((P.horizontal_fit_hasDerivAt hz).sub (baseDatum_derivative x)))
  exact ((P.siteCutoff j).horizontal_fit_hasDerivAt hz).unique h

theorem AdmissiblePair.siteCutoff_vertical (P : AdmissiblePair) (j : ℕ) {x y : ℝ}
    (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    (P.siteCutoff j).verticalDerivative (point x y) =
      siteMultiplier j x*P.verticalDerivative (point x y) := by
  have h := (((P.vertical_fit_hasDerivAt hz).sub_const (baseDatum x)).const_mul
    (siteMultiplier j x)).const_add (baseDatum x)
  exact ((P.siteCutoff j).vertical_fit_hasDerivAt hz).unique h

theorem AdmissiblePair.siteCutoff_intact_bound (P : AdmissiblePair) (j : ℕ) {z : Plane}
    (hz : z ∈ unitSquare) (hB : |P.fit z|≤5) : |(P.siteCutoff j).fit z|≤5 := by
  let χ := siteMultiplier j (coordCLM 0 z)
  let G := stripBaseImage z
  obtain ⟨hχ0,hχ1⟩ := siteMultiplier_bounds j (coordCLM 0 z)
  have hg : |G|≤2 := baseDatum_bounded_in_unit (Ioo_subset_Icc_self hz.1)
  have hG : |G|≤5 := hg.trans (by norm_num)
  change |G+χ*(P.fit z-G)| ≤ _
  rw [show G+χ*(P.fit z-G)=χ*P.fit z+(1-χ)*G by ring]
  have h := abs_add_le (χ*P.fit z) ((1-χ)*G)
  rw [abs_mul,abs_mul,abs_of_nonneg hχ0,abs_of_nonneg (sub_nonneg.mpr hχ1)] at h
  have h1 := mul_le_mul_of_nonneg_left hB hχ0
  have h2 := mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hχ1)
  linarith only [h,h1,h2]

theorem AdmissiblePair.siteCutoff_near_seam (P : AdmissiblePair) (j : ℕ) (right : Bool)
    {x : ℝ} (hx : |x-siteSeam j right|≤radius j/4) (y : ℝ) :
    (P.siteCutoff j).fit (point x y) = baseDatum x := by
  rw [P.siteCutoff_fit_point,siteMultiplier_zero_near right hx,zero_mul,add_zero]

theorem AdmissiblePair.siteCutoff_twist (P : AdmissiblePair) (j : ℕ) (y : ℝ) :
    FitHasTestTwist j (fun x => (P.siteCutoff j).fit (point x y)) := by
  let A := testLeft j
  let B := testRight j
  have hr : 0<radius j/4 := by have h := radius_pos j; positivity
  have hNear (right : Bool) : (fun x => (P.siteCutoff j).fit (point x y))
        =ᶠ[𝓝 (siteSeam j right)] baseDatum := by
    have hn := Metric.ball_mem_nhds (siteSeam j right) hr
    filter_upwards [hn] with x hx
    apply P.siteCutoff_near_seam j right _ y
    exact (by simpa only [Metric.mem_ball,Real.dist_eq] using hx :
      |x-siteSeam j right| < radius j/4).le
  refine ⟨baseDatum A,baseDatum B,rfl,?_,?_⟩
  · apply (((baseDatum_continuous_refit.continuousAt : ContinuousAt baseDatum A).tendsto).mono_left
      nhdsWithin_le_nhds).congr'
    exact (hNear false).symm.filter_mono nhdsWithin_le_nhds
  · apply (((baseDatum_continuous_refit.continuousAt : ContinuousAt baseDatum B).tendsto).mono_left
      nhdsWithin_le_nhds).congr'
    exact (hNear true).symm.filter_mono nhdsWithin_le_nhds

#print axioms siteCollar_affine_data
#print axioms AdmissiblePair.siteCutoff_horizontal
#print axioms AdmissiblePair.siteCutoff_vertical
#print axioms AdmissiblePair.siteCutoff_twist

end
end MumfordShah
