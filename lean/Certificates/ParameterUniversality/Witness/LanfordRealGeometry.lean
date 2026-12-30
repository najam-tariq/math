import Witness.LanfordRealSeries
import Witness.DeepReturnRigidity

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

private theorem lanford_square_coordinate_bounds {x : ℝ} (hx : |x|≤1) :
    |(x^2-1)/(5/2)| ≤ (2:ℝ)/5 := by
  have hh : x^2≤1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs,one_pow] using hh
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by norm_num))]
  nlinarith only [sq_nonneg x]

/-- Explicit loose bounds on the factored map that hold for
the entire coefficient-norm ball, not just for its center. -/
theorem LanfordCoefficientEnclosure.series_bounds {u : ℝ} {ν : ℕ → ℝ}
    (H : LanfordCoefficientEnclosure u ν) {z : ℝ} (hz : |z| ≤ (2:ℝ)/5) :
    (11862:ℝ)/10000 ≤ lanfordSeries u ν z ∧
      lanfordSeries u ν z ≤ (16128:ℝ)/10000 ∧
      |deriv (lanfordSeries u ν) z| ≤ (532:ℝ)/1000 := by
  obtain ⟨hlo,hhi,hs,hMass⟩ := H.coarse
  have hb := abs_le.mp (lanfordSeries_value_bound (u:=u) hs hz)
  have hd := lanfordSeries_derivative_bound (u:=u) hs hz
  exact ⟨by linarith only [hlo,hMass,hb.1],by linarith only [hhi,hMass,hb.2],hd.trans hMass.le⟩

theorem lanfordRawMap_hasDerivAt {u : ℝ} {ν : ℕ → ℝ} (hν : Summable (fun n => |ν n|))
    {x : ℝ} (hx : |(x^2-1)/(5/2)|<1) :
    HasDerivAt (lanfordRawMap u ν)
      (-(2*x*lanfordSeries u ν ((x^2-1)/(5/2))+
        x^2*((4/5)*x)*deriv (lanfordSeries u ν) ((x^2-1)/(5/2)))) x := by
  have hSq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using (hasDerivAt_id x).pow 2
  have hZ : HasDerivAt (fun y : ℝ => (y^2-1)/(5/2)) ((4/5)*x) x := by
    convert (hSq.sub_const 1).div_const (5/2) using 1
    ring
  have hH := HasDerivAt.comp (h:=fun y : ℝ => (y^2-1)/(5/2)) x
    (lanfordSeries_analyticAt (u:=u) hν hx).differentiableAt.hasDerivAt hZ
  have hd := (hSq.mul hH).const_sub 1
  convert hd using 1
  simp only [Function.comp_apply]
  ring

/-- The same coefficient ball proves a negative derivative
bound with a factor x all the way to the tip. -/
theorem LanfordCoefficientEnclosure.raw_slope {u : ℝ} {ν : ℕ → ℝ}
    (H : LanfordCoefficientEnclosure u ν) {x : ℝ} (hx : x∈Icc 0 1) :
    (194:ℝ)/100*x ≤ -deriv (lanfordRawMap u ν) x := by
  have hz := lanford_square_coordinate_bounds (abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩)
  obtain ⟨hLo,_,hDer⟩ := H.series_bounds hz
  have hD := (abs_le.mp hDer).1
  have hd := (lanfordRawMap_hasDerivAt (u:=u) H.coarse.2.2.1 (hz.trans_lt (by norm_num))).deriv
  rw [hd,neg_neg]
  have hX : x^2 ≤ 1 := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),hx.2]
  have hterm₁ := mul_le_mul_of_nonneg_left hLo (show 0 ≤ 2*x by positivity [hx.1])
  have hterm₂ := mul_le_mul_of_nonneg_left hD (show 0≤x^2*((4/5)*x) by positivity [hx.1])
  have hterm₃ := mul_le_mul_of_nonneg_right hX (show 0 ≤ (532:ℝ)/1000*((4/5)*x) by positivity [hx.1])
  nlinarith only [hterm₁,hterm₂,hterm₃,hx.1]

theorem LanfordCoefficientEnclosure.raw_lower {u : ℝ} {ν : ℕ → ℝ}
    (H : LanfordCoefficientEnclosure u ν) {x : ℝ} (hx : |x|≤1) :
    1-((16128:ℝ)/10000)*x^2 ≤ lanfordRawMap u ν x := by
  have hh := (H.series_bounds (lanford_square_coordinate_bounds hx)).2.1
  unfold lanfordRawMap
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]

/-- The second derivative at the old tip is minus twice the
factored value; use the analytic germ's exact two-jet. -/
theorem lanfordRawMap_second_at_zero {u : ℝ} {ν : ℕ → ℝ}
    (hν : Summable (fun n => |ν n|)) :
    deriv (deriv (lanfordRawMap u ν)) 0=-2*lanfordSeries u ν (-(2:ℝ)/5) := by
  have hZ : AnalyticAt ℝ (fun x : ℝ => (x^2-1)/(5/2)) 0 :=
    (analyticAt_id.pow 2 |>.sub analyticAt_const).div_const
  have hH := (lanfordSeries_analyticAt (u:=u) hν (z:=-(2:ℝ)/5) (by norm_num)).comp_of_eq'
    hZ (by norm_num)
  have hJ := AnalyticScalarTwoJet.canonical hH
  have hJ' : AnalyticScalarTwoJet (fun x : ℝ => lanfordSeries u ν ((x^2-1)/(5/2))) 0
      (lanfordSeries u ν (-(2:ℝ)/5))
      (deriv (fun x : ℝ => lanfordSeries u ν ((x^2-1)/(5/2))) 0)
      (deriv (deriv (fun x : ℝ => lanfordSeries u ν ((x^2-1)/(5/2)))) 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),
      show ((0:ℝ)-1)/(5/2)=-(2:ℝ)/5 by norm_num] using hJ
  have ht := AnalyticScalarTwoJet.id 0
  have hh := (AnalyticScalarTwoJet.const 0 1).add
    ((AnalyticScalarTwoJet.const 0 (-1)).mul ((ht.mul ht).mul hJ'))
  have hf : AnalyticScalarTwoJet (lanfordRawMap u ν) 0 1 0
      (-2*lanfordSeries u ν (-(2:ℝ)/5)) := by
    convert hh using 1
    · funext x
      unfold lanfordRawMap
      ring
    · ring
    · ring
    · ring
  exact hf.second

/-- Extend the real analytic old-core germ to an even,
globally smooth representative without changing it on an
open collar of the symmetric old interval. -/
theorem lanfordRawMap_exists_smooth_even_extension {u : ℝ} {ν : ℕ → ℝ}
    (hν : Summable (fun n => |ν n|)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder F ∧ Function.Even F ∧
      ∀ x∈Icc (-1) 1, F =ᶠ[𝓝 x] lanfordRawMap u ν := by
  let J := Icc (-(1:ℝ)/10) (11/10)
  let U := Ioo (-(1:ℝ)/5) (6/5)
  have hJ : J⊆U := by
    intro x hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨ρ,hρ,_,hρU,_,hρOne⟩ := exists_interval_plateau isCompact_Icc
    (show J.Nonempty from ⟨0,by constructor <;> norm_num⟩) hJ
  let F := fun x => ρ (x^2)*lanfordRawMap u ν x
  have hSq : ContDiff ℝ shapeSmoothOrder (fun x : ℝ => x^2) := contDiff_id.pow 2
  have hF : ContDiff ℝ shapeSmoothOrder F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x^2∈tsupport ρ
    · have hh := hρU hx
      have hA : |(x^2-1)/(5/2)|<1 := by
        rw [abs_lt]
        exact ⟨by linarith only [sq_nonneg x],by linarith only [hh.2]⟩
      exact ((hρ.comp hSq).contDiffAt).mul
        ((lanfordRawMap_analyticAt (u:=u) hν hA).contDiffAt.of_le le_top)
    · have hr : F =ᶠ[𝓝 x] 0 := by
        have hOpen : IsOpen ((fun y : ℝ => y^2) ⁻¹' (tsupport ρ)ᶜ) :=
          (isClosed_tsupport ρ).isOpen_compl.preimage hSq.continuous
        filter_upwards [hOpen.mem_nhds hx] with y hy
        have hh : ρ (y^2)=0 := notMem_support.mp fun h => hy (subset_tsupport ρ h)
        simp [F,hh]
      exact contDiffAt_const.congr_of_eventuallyEq hr
  refine ⟨F,hF,fun x => ?_,fun x hx => ?_⟩
  · change ρ ((-x)^2)*lanfordRawMap u ν (-x)=ρ (x^2)*lanfordRawMap u ν x
    rw [neg_sq,lanfordRawMap_even]
  · have hxSq : x^2≤1 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
      simpa only [sq_abs,one_pow] using h
    let J' := Ioo (-(1:ℝ)/10) (11/10)
    have hmem : x^2∈J' := ⟨by linarith only [sq_nonneg x],by linarith only [hxSq]⟩
    have ho : IsOpen ((fun y : ℝ => y^2) ⁻¹' J') := isOpen_Ioo.preimage hSq.continuous
    filter_upwards [ho.mem_nhds hmem] with y hy
    have hp : ρ (y^2)=1 := hρOne (Ioo_subset_Icc_self hy)
    simp [F,hp]

#print axioms LanfordCoefficientEnclosure.series_bounds
#print axioms LanfordCoefficientEnclosure.raw_slope
#print axioms lanfordRawMap_second_at_zero
#print axioms lanfordRawMap_exists_smooth_even_extension

end
end FeigenbaumTangency
