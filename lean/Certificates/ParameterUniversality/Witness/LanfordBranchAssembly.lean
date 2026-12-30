import Witness.LanfordRealGeometry

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The real data required of the normalized branch,
certified from the coefficient enclosure. -/
structure LanfordBranchSetup (u : ℝ) (ν : ℕ → ℝ)
    (F : ℝ → ℝ) (a : ℝ) (ψ W U : ℝ → ℝ) (q : ℝ) : Prop where
  agrees_near_old : ∀ x∈Icc (-1) 1, F =ᶠ[𝓝 x] lanfordRawMap u ν
  scale_formula : a = u/10-1
  scale_interval : a∈Ioo ((399:ℝ)/1000) (2/5)
  chart : SquarePushforwardChart F ψ W U (-a) 1
  branch : TangencyRightBranch F ψ a
  old_analytic : AnalyticOnNhd ℝ F (Icc (-1) 1)
  peak : deriv (deriv F) 0 < 0
  anchor : (74:ℝ)/100 < F a
  slope : ∀ x∈Icc 0 1, (194:ℝ)/100*x ≤ -deriv F x
  coding_slope : ∀ x∈Icc (F a) 1, a < -deriv F x
  repelling_domain : q∈Ioo ((53:ℝ)/100) 1
  repelling_fixed : F q=q
  repelling_slope : deriv F q < -1

/-- The explicit Lanford enclosure alone supplies the real
branch shape, anchor, coding slope, and an actual right
repeller. No numerical evaluation of an unspecified map is
used: all margins are valid for the full coefficient ball. -/
theorem LanfordCoefficientEnclosure.exists_branch_setup {u : ℝ} {ν : ℕ → ℝ}
    (H : LanfordCoefficientEnclosure u ν) :
    ∃ F a ψ W U q, LanfordBranchSetup u ν F a ψ W U q := by
  obtain ⟨hu₀,hu₁,hν,_⟩ := H.coarse
  obtain ⟨F,hF,hEven,hEq⟩ := lanfordRawMap_exists_smooth_even_extension (u:=u) hν
  let a := u/10-1
  have haI : a∈Ioo ((399:ℝ)/1000) (2/5) :=
    ⟨by dsimp [a]; linarith only [hu₀],by dsimp [a]; linarith only [hu₁]⟩
  have ha : 0 < a := by linarith only [haI.1]
  have ha₁ : a < 1 := by linarith only [haI.2]
  have h0Old : (0:ℝ)∈Icc (-1) 1 := by norm_num
  have h1Old : (1:ℝ)∈Icc (-1) 1 := by norm_num
  have hF0 : F 0=1 :=
    (hEq 0 h0Old).eq_of_nhds.trans (by simp [lanfordRawMap])
  have hF1 : F 1= -a := by
    rw [(hEq 1 h1Old).eq_of_nhds]
    simp [lanfordRawMap,lanfordSeries,a]
  have hFAnalytic : AnalyticOnNhd ℝ F (Icc (-1) 1) := by
    intro x hx
    have hsq : x^2≤1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
      simpa only [sq_abs,one_pow] using hh
    have hAbs : |(x^2-1)/(5/2)|<1 := by
      rw [abs_lt]
      exact ⟨by linarith only [sq_nonneg x],by linarith only [hsq]⟩
    exact (lanfordRawMap_analyticAt (u:=u) hν hAbs).congr (hEq x hx).symm
  have hMax : deriv (deriv F) 0 < 0 := by
    rw [(Filter.EventuallyEq.deriv (hEq 0 h0Old)).deriv_eq,lanfordRawMap_second_at_zero hν]
    have hA := (H.series_bounds (z:=-(2:ℝ)/5) (by norm_num)).1
    linarith only [hA]
  have hSlope (x : ℝ) (hx : x∈Icc 0 1) : (194:ℝ)/100*x ≤ -deriv F x := by
    have hOld : x∈Icc (-1:ℝ) 1 := ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1,hx.2⟩
    rw [(hEq x hOld).deriv_eq]
    exact H.raw_slope hx
  have hDown (x : ℝ) (hx : x∈Ioc 0 1) : deriv F x < 0 := by
    have hh := hSlope x ⟨hx.1.le,hx.2⟩
    have ht : 0 < (194:ℝ)/100*x := by positivity [hx.1]
    linarith only [hh,ht]
  have haOld : a∈Icc (-1:ℝ) 1 := ⟨by linarith only [ha],ha₁.le⟩
  have haSq : a^2 ≤ ((2:ℝ)/5)^2 := pow_le_pow_left₀ ha.le haI.2.le _
  have hFa : (74:ℝ)/100 < F a := by
    have hh := H.raw_lower (abs_le.mpr haOld)
    rw [←(hEq a haOld).eq_of_nhds] at hh
    linarith only [hh,haSq]
  have hAnchor : a < F a := by linarith only [haI.2,hFa]
  have hPosAnalytic : AnalyticOnNhd ℝ F (Icc 0 1) := hFAnalytic.mono
    (fun x hx => ⟨(by norm_num : (-1:ℝ)≤0).trans hx.1,hx.2⟩)
  obtain ⟨W,ψ,U,C,R⟩ := square_chart_from_analytic_branch ha ha₁ hF hPosAnalytic hEven hF0 hF1 hMax hDown
  obtain ⟨q,⟨hq,hqF,_⟩,_⟩ := R.existsUnique_old_right_fixedPoint hAnchor
  have hProbe : (53:ℝ)/100 < F ((53:ℝ)/100) := by
    have hh := H.raw_lower (x:=(53:ℝ)/100) (by norm_num)
    rw [←(hEq _ (by norm_num)).eq_of_nhds] at hh
    norm_num at hh
    linarith only [hh]
  have hqLo : (53:ℝ)/100 < q := by
    by_contra! hh
    have hj : F ((53:ℝ)/100) ≤ F q :=
      R.decreasing.antitoneOn (Ioo_subset_Icc_self hq) (by norm_num) hh
    linarith only [hProbe,hj,hqF,hh]
  have hqRepel : deriv F q < -1 := by
    have hh := hSlope q (Ioo_subset_Icc_self hq)
    linarith only [hh,hqLo]
  have hBandSlope (x : ℝ) (hx : x∈Icc (F a) 1) : a < -deriv F x := by
    have hx0 : 0≤x := by linarith only [hx.1,hFa]
    have hh := hSlope x ⟨hx0,hx.2⟩
    linarith only [hx.1,hFa,hh,haI.2]
  exact ⟨F,a,ψ,W,U,q,⟨hEq,rfl,haI,C,R,hFAnalytic,hMax,hFa,hSlope,hBandSlope,
    ⟨hqLo,hq.2⟩,hqF,hqRepel⟩⟩

/-- Equality on the old interval transports the renormalization
equation of the series map to its smooth real representative. -/
theorem LanfordBranchSetup.fixed_equation_of_raw
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (D : LanfordBranchSetup u ν F a ψ W U q)
    (hRaw : ∀ x∈Icc (-a) 1,
      lanfordRawMap u ν (lanfordRawMap u ν (-a*x))= -a*lanfordRawMap u ν x) :
    ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x := by
  intro x hx
  have hOld : Icc (-a) 1 ⊆ Icc (-1:ℝ) 1 :=
    fun x hx => ⟨by linarith only [hx.1,D.branch.scale_lt_one],hx.2⟩
  have hS := (scale_branch_maps D.branch.scale_pos D.branch.scale_lt_one).1 hx
  have hxS := hOld ((scale_branch_maps D.branch.scale_pos D.branch.scale_lt_one).2 hS)
  have hFMaps := D.chart.old_mapsTo hxS
  rw [(D.agrees_near_old _ (hOld hFMaps)).eq_of_nhds,
    (D.agrees_near_old _ hxS).eq_of_nhds,(D.agrees_near_old _ (hOld hx)).eq_of_nhds]
  exact hRaw x hx

/-- For a fixed point in the published coefficient enclosure,
the real Cantor orbit needs no independent slope, contraction,
or topological dynamics hypotheses. -/
theorem LanfordBranchSetup.cantor_of_raw_fixed_equation
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (D : LanfordBranchSetup u ν F a ψ W U q)
    (hRaw : ∀ x∈Icc (-a) 1,
      lanfordRawMap u ν (lanfordRawMap u ν (-a*x))= -a*lanfordRawMap u ν x) :
    Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) := by
  have hFixed := D.fixed_equation_of_raw hRaw
  have hFa : a<F a := by linarith only [D.anchor,D.scale_interval.2]
  obtain ⟨κ,hκ,hκ₁,hV⟩ := D.branch.exists_coding_contraction_of_slope D.chart hFa hFixed D.coding_slope
  exact D.branch.cantorOrbitData_of_fixed_equation D.chart hFa hFixed hκ hκ₁ hV

#print axioms LanfordCoefficientEnclosure.exists_branch_setup
#print axioms LanfordBranchSetup.fixed_equation_of_raw
#print axioms LanfordBranchSetup.cantor_of_raw_fixed_equation

end
end FeigenbaumTangency
