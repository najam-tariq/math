import NT.MultilinearAlgebra.RealEigenvectors.SmallCoordinate

open Filter Set MvPolynomial
open scoped BigOperators Topology

namespace Qi.RealConstruction

/-- Each projective line admits a representative on the sup-norm unit surface. -/
def unitBoundary : Set R3 := {x | ‖x‖=1}

theorem unitBoundary_compact : IsCompact unitBoundary := by
  convert isCompact_sphere (0 : R3) 1 using 1
  ext x
  simp [unitBoundary]

theorem unitBoundary_ne_zero {x : R3} (hx : x ∈ unitBoundary) : x ≠ 0 := by
  intro e
  simp [unitBoundary,e] at hx

theorem unitBoundary_box {x : R3} (hx : x ∈ unitBoundary) (i : Fin 3) : |x i| ≤ 1 := by
  have hh : ‖x‖=1 := hx
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i).trans_eq hh

theorem unitBoundary_coordinate {x : R3} (hx : x ∈ unitBoundary) : ∃ i : Fin 3, |x i|=1 := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |x i|)
    (Finset.univ_nonempty)
  refine ⟨i,(unitBoundary_box hx i).antisymm ?_⟩
  have hh : ‖x‖ ≤ |x i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun j => by simpa only [Real.norm_eq_abs] using h j (Finset.mem_univ j)
  exact (show ‖x‖=1 from hx) ▸ hh

noncomputable def chartRatio (i : Fin 3) (x : R3) : ChartVec i := fun j => x j.val/x i

theorem chartRatio_recover (i : Fin 3) {x : R3} (hi : x i ≠ 0) :
    chartIn i (chartRatio i x)=(x i)⁻¹ • x := by
  funext j
  by_cases h : j=i
  · subst j
    simp [chartIn_self,hi]
  · simp [chartIn,chartRatio,h,div_eq_mul_inv,mul_comm]

theorem chartRatio_box {i : Fin 3} {x : R3} (hx : x ∈ unitBoundary)
    (hi : (3/4:ℝ) ≤ |x i|) (j : ChartIndex i) : |chartRatio i x j| ≤ 2 := by
  rw [chartRatio,abs_div,div_le_iff₀ (by linarith)]
  linarith [unitBoundary_box hx j.val]

theorem smooth_chartRatio (i : Fin 3) {x : R3} (hi : x i ≠ 0) :
    ContDiffAt ℝ 2 (chartRatio i) x := by
  apply contDiffAt_pi.mpr
  intro j
  unfold chartRatio
  fun_prop (disch := exact hi)

def largeRegion (i : Fin 3) : Set R3 := unitBoundary ∩ {x | (3/4:ℝ) ≤ |x i|}

theorem largeRegion_compact (i : Fin 3) : IsCompact (largeRegion i) :=
  unitBoundary_compact.inter_right (isClosed_le continuous_const (by fun_prop))

theorem largeRegion_ne_zero_coord {i : Fin 3} {x : R3} (hx : x ∈ largeRegion i) :
    x i ≠ 0 := by
  have hi : (3/4:ℝ) ≤ |x i| := hx.2
  intro e
  rw [e,abs_zero] at hi
  norm_num at hi

/-- The hypotheses shared by the archived reference and each jet interpolation function. -/
structure RationalChartData (g : R3 → ℝ) where
  U : (i : Fin 3) → ChartPolynomial i
  V : (i : Fin 3) → ChartPolynomial i
  smooth : ∀ x ≠ 0, ContDiffAt ℝ 2 g x
  scale : ∀ (x : R3) (r : ℝ), r ≠ 0 → g (r • x) = g x
  den_ge_one : ∀ i z, 1 ≤ eval z (V i)
  eval_chart : ∀ i z, eval z (U i)/eval z (V i)=g (chartIn i z)

noncomputable def referenceChartData : RationalChartData transportedScore where
  U i := restrictChart i referenceNumeratorPoly
  V i := restrictChart i referenceDenominatorPoly
  smooth _ hx := (smooth_transportedScore hx).of_le le_top
  scale x r hr := transportedScore_scale x (r := r) hr
  den_ge_one := reference_chart_denominator
  eval_chart i z := by
    simp only [eval_restrictChart]
    exact eval_reference_poly (chartIn_ne_zero i z)

private theorem normalizedPair_scale (u v x : R3) {r : ℝ} (hr : r ≠ 0) :
    normalizedPair u v (r • x)=normalizedPair u v x := by
  unfold normalizedPair
  simp only [dot_scale_r,dot_scale_l]
  rw [show r*dot u x*(r*dot v x)=r^2*(dot u x*dot v x) by ring,
    show r*(r*dot x x)=r^2*dot x x by ring,mul_div_mul_left _ _ (pow_ne_zero _ hr)]

theorem interpolation_scale (i : Fin 3) (v x : R3) {r : ℝ} (hr : r ≠ 0) :
    interpolation i v (r • x)=interpolation i v x := by
  simp only [interpolation,interpolationWeight,normalizedPair_scale _ _ _ hr]

theorem smooth_interpolation (i : Fin 3) (v : R3) {x : R3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (interpolation i v) x := by
  let u := fun y : R3 => eval y (interpolationNumeratorPoly i v)
  let d := fun y : R3 => eval y interpolationDenominatorPoly
  have hd : d x ≠ 0 := by
    simp only [d,interpolationDenominatorPoly,map_pow,eval_polyQ]
    exact pow_ne_zero _ (dot_self_pos hx).ne'
  have h : ContDiffAt ℝ 2 (fun y => u y/d y) x :=
    ((smooth_mvEval _).of_le (show (2:WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt.div
      ((smooth_mvEval _).of_le (show (2:WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt hd
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hx] with y hy
  exact (eval_interpolation_poly i v hy).symm

noncomputable def interpolationChartData (i : Fin 3) (j : Fin 2) :
    RationalChartData (interpolation i (tangent i j)) where
  U c := restrictChart c (interpolationNumeratorPoly i (tangent i j))
  V c := restrictChart c interpolationDenominatorPoly
  smooth _ hx := smooth_interpolation i _ hx
  scale x r hr := interpolation_scale i (tangent i j) x (r := r) hr
  den_ge_one := interpolation_chart_denominator
  eval_chart c z := by
    simp only [eval_restrictChart]
    exact eval_interpolation_poly i _ (chartIn_ne_zero c z)

theorem approximationDenominator_ge_one {m : ℕ} (hm : Even m)
    {x : R3} (hx : x ∈ unitBoundary) : 1 ≤ approximationDenominator m x := by
  obtain ⟨i,hi⟩ := unitBoundary_coordinate hx
  have h : x i^m=1 := by
    rw [← abs_of_nonneg (hm.pow_nonneg (x i)),abs_pow,hi,one_pow]
  rw [← h]
  exact Finset.single_le_sum (f := fun j : Fin 3 => x j^m) (fun j _ => hm.pow_nonneg _) (Finset.mem_univ i)

theorem approximationDenominator_pos {m : ℕ} (hm : Even m)
    {x : R3} (hx : x ≠ 0) : 0 < approximationDenominator m x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hp : 0 < x i^m :=
    lt_of_le_of_ne (hm.pow_nonneg _) (Ne.symm (pow_ne_zero m hi))
  exact hp.trans_le
    (Finset.single_le_sum (f := fun j : Fin 3 => x j^m) (fun j _ => hm.pow_nonneg _) (Finset.mem_univ i))

theorem smooth_approximationDenominator (m : ℕ) : ContDiff ℝ ⊤ (approximationDenominator m) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow m

theorem jet_approximationDenominator (m : ℕ) {x : R3} (hx : x ∈ unitBoundary)
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (approximationDenominator m) x‖ ≤ 3*((m:ℝ)+1)^2 := by
  unfold approximationDenominator
  have hs (i : Fin 3) : ContDiffAt ℝ k (fun y : R3 => (y i)^m) x :=
    ((contDiff_apply ℝ ℝ i).pow m).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hs i)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 3, ((m:ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa using jet_coordinate_pow i x zero_le_one le_rfl (unitBoundary_box hx i) le_rfl hk
    _ = _ := by simp [nsmul_eq_mul]

#print axioms unitBoundary_coordinate
#print axioms referenceChartData
#print axioms interpolationChartData
#print axioms jet_approximationDenominator

end Qi.RealConstruction
