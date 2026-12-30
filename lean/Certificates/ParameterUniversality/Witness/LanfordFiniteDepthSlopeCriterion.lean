import Witness.LanfordExtendedCrossingComplete
import Witness.FirstNewRoots

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid.ExtendedCrossing
noncomputable section

/-- The quantitative slope left by the widened coefficient check. -/
theorem LanfordCertifiedPhaseGraph.extended_endpoint_slope {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ∀ x∈lanfordExtendedCrossing, ∀ y∈lanfordExtendedCrossing, x≤y →
      (y-x)/2≤lanfordRealCoeffMap (g.orbit 32 y) 1-lanfordRealCoeffMap (g.orbit 32 x) 1 := by
  let v := LanfordGrid.Point.weightedRow (vector 12)
  let E := (err 12:ℝ)/(LanfordGrid.unit:ℝ)
  have hI : 10*(vector 12).getD 0 0+err 12≤ -5*LanfordGrid.unit := by decide +kernel
  have hIR : 10*((vector 12).getD 0 0:ℝ)+(err 12:ℝ)≤ -5*(LanfordGrid.unit:ℝ) := by
    exact_mod_cast hI
  have hHead : v 0+E ≤ -5 := by
    change lanfordWeight (LanfordGrid.coeffs (vector 12) LanfordGrid.unit) 0+
      (err 12:ℝ)/(LanfordGrid.unit:ℝ)≤ -5
    rw [lanfordWeight_zero,LanfordGrid.coeffs_apply,←mul_div_assoc,←add_div]
    exact (div_le_iff₀ LanfordGrid.unitR_pos).2 hIR
  intro x hx y hy hxy
  have h := (g.extended_crossing_chords hp hN 12 le_rfl).2 x hx y hy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),show (12:ℕ)+20=32 by decide] at h
  change ‖g.orbit 32 y-g.orbit 32 x-(y-x) • v‖≤E*(y-x) at h
  have hh := (abs_le.mp ((wiener_abs_coeff_le (g.orbit 32 y-g.orbit 32 x-(y-x) • v) 0).trans h)).2
  change g.orbit 32 y 0-g.orbit 32 x 0-(y-x)*v 0≤E*(y-x) at hh
  have hm := mul_le_mul_of_nonneg_right hHead (sub_nonneg.mpr hxy)
  rw [lanfordRealCoeffMap_endpoint,lanfordRealCoeffMap_endpoint]
  linarith only [hm,hh]

/-- A uniform quadratic secant remainder is enough to transfer a
strict lower slope from the limit to finite depth. No derivative of
the limiting endpoint is needed. -/
theorem eventually_strictMonoOn_of_quadratic_secants
    {H : ℕ → ℝ → ℝ} {Z : ℝ → ℝ} {l u w k M : ℝ}
    (hw : 0 < w) (hk : 0 < k) (hM : 0 ≤ M)
    (hSlope : ∀ x∈Icc l (u+w), ∀ y∈Icc l (u+w), x≤y → k*(y-x)≤Z y-Z x)
    (hValue : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x∈Icc l (u+w), |H n x-Z x|≤ε)
    (hSecant : ∀ᶠ n in atTop, ∀ x∈Icc l u, ∃ D : ℝ,
      ∀ y∈Icc l (u+w), |H n y-H n x-D*(y-x)|≤M*(y-x)^2) :
    ∀ᶠ n in atTop, StrictMonoOn (H n) (Icc l u) := by
  let δ := min w (k/(4*(M+1)))
  have hm1 : 0<M+1 := by linarith only [hM]
  have hd : 0<δ := lt_min hw (div_pos hk (mul_pos (by norm_num) hm1))
  have hdw : δ≤w := min_le_left _ _
  have hdk : M*δ≤k/4 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hm1)).1
      (show δ≤k/(4*(M+1)) from min_le_right _ _)
    nlinarith only [hh,hd]
  let ε := k*δ/8
  have he : 0<ε := div_pos (mul_pos hk hd) (by norm_num)
  have hSub : Icc l u⊆Icc l (u+w) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right hw.le)
  filter_upwards [hValue ε he,hSecant] with n ha hb x hx y hy hxy
  obtain ⟨D,hD⟩ := hb x hx
  have hxδ : x+δ∈Icc l (u+w) :=
    ⟨hx.1.trans (le_add_of_nonneg_right hd.le),add_le_add hx.2 hdw⟩
  have hRef := hSlope x (hSub hx) (x+δ) hxδ (le_add_of_nonneg_right hd.le)
  have hR := (abs_le.mp (hD (x+δ) hxδ)).2
  rw [add_sub_cancel_left] at hRef hR
  have hv₁ := (abs_le.mp (ha x (hSub hx))).2
  have hv₂ := (abs_le.mp (ha (x+δ) hxδ)).1
  have hMδ := mul_le_mul_of_nonneg_right hdk hd.le
  have hDδ : (k/2)*δ≤D*δ := by
    dsimp only [ε] at hv₁ hv₂
    nlinarith only [hRef,hR,hv₁,hv₂,hMδ]
  have hDmin : k/2≤D := le_of_mul_le_mul_right hDδ hd
  by_cases h : y-x≤δ
  · have hP : 0<y-x := sub_pos.mpr hxy
    have hMain := mul_le_mul_of_nonneg_right hDmin hP.le
    have hBound := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h hM).trans hdk) hP.le
    have hh := (abs_le.mp (hD y (hSub hy))).1
    have hj := mul_pos (by linarith only [hk] : 0<k/4) hP
    nlinarith only [hMain,hBound,hh,hj]
  · have hP := mul_lt_mul_of_pos_left (lt_of_not_ge h) hk
    have hF := hSlope x (hSub hx) y (hSub hy) hxy.le
    have hv₃ := (abs_le.mp (ha y (hSub hy))).1
    have hkδ := mul_pos hk hd
    dsimp only [ε] at hv₁ hv₃
    linarith only [hP,hF,hv₁,hv₃,hkδ]

/-- Local selection using only the two required periods. The old
window excludes additional inherited zeros, the gap excludes the new
period, and the next window identifies its first root. -/
theorem firstNewAfter_of_adjacent_period_windows
    {G : ℝ → ℝ → ℝ} {c l u l' u' prev next : ℝ} {m M : ℕ}
    (hp : prev∈Icc l u) (hn : next∈Icc l' u') (hGap : u<l')
    (hnR : IsPeriodicPt (G next) M c)
    (hInherit : ∀ p∈Icc l u, IsPeriodicPt (G p) M c → IsPeriodicPt (G p) m c)
    (hOld : ∀ p∈Icc l u, IsPeriodicPt (G p) m c → p=prev)
    (hSep : ∀ p∈Icc u l', ¬ IsPeriodicPt (G p) M c)
    (hNew : ∀ p∈Icc l' u', IsPeriodicPt (G p) M c → next≤p) :
    firstNewAfter G c M prev next := by
  refine ⟨⟨hp.2.trans_lt (hGap.trans_le hn.1),hnR⟩,?_⟩
  intro p hz
  change prev<p ∧ IsPeriodicPt (G p) M c at hz
  by_cases h : p≤u
  · have hb : p∈Icc l u := ⟨hp.1.trans hz.1.le,h⟩
    exact (hz.1.ne' (hOld p hb (hInherit p hb hz.2))).elim
  · have hb : u≤p := (lt_of_not_ge h).le
    by_cases h' : p≤l'
    · exact (hSep p ⟨hb,h'⟩ hz.2).elim
    · by_cases h'' : p≤u'
      · exact hNew p ⟨(lt_of_not_ge h').le,h''⟩ hz.2
      · exact hn.2.trans (lt_of_not_ge h'').le

#print axioms LanfordCertifiedPhaseGraph.extended_endpoint_slope
#print axioms eventually_strictMonoOn_of_quadratic_secants
#print axioms firstNewAfter_of_adjacent_period_windows

end
end FeigenbaumTangency
