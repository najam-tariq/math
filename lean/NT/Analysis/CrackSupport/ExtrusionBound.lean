import NT.Analysis.CrackSupport.VerticalExtrusionEnergy
import NT.Analysis.CrackSupport.StripDatumStability

open Set MeasureTheory
open scoped ENNReal Interval

namespace MumfordShah
noncomputable section

/-- Neumann stationarity makes the mean fit residual vanish. Its slope
has absolute value at most two, which bounds the residual by twice the
length of the fitted interval, including its endpoints. -/
theorem middleRefit_residual_le_length {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |(middleRefit μ j a b).f x-(liftedTrial j).f x|≤2*(b-a) := by
  let G := liftedTrial j
  let u := middleRefit μ j a b
  let F (t : ℝ) := u.f t-G.f t
  let D (t : ℝ) := u.d t-G.d t
  have hF : Continuous F := u.continuous.sub G.continuous
  have hDer (t : ℝ) : HasDerivAt F (D t) t := (u.derivative t).sub (G.derivative t)
  have hD (t : ℝ) (ht : t ∈ Icc a b) : ‖D t‖≤2 := by
    obtain ⟨hu0,hu2⟩ := middleRefit_slope_bounds hμ hab j t ht
    have hG0 : 0≤G.d t := (liftedSlope_bounds j t).1.le
    have hG2 : G.d t≤2 := (liftedSlope_bounds j t).2.le
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [D]; linarith only [hu0,hG2],by dsimp [D]; linarith only [hu2,hG0]⟩
  obtain ⟨ha,hb⟩ := neumannRefit_endpoints hμ hab G.continuous
  have hO : Fitted μ G.f u a b := neumannRefit_fitted μ a b G.continuous
  have hI : (∫ t in a..b, μ^2*F t) = u.d b-u.d a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hO ((continuous_const.mul hF).intervalIntegrable _ _)
  change u.d a=0 at ha
  change u.d b=0 at hb
  rw [intervalIntegral.integral_const_mul,ha,hb,sub_self] at hI
  have hZero : (∫ t in a..b, F t) = 0 := (mul_eq_zero.mp hI).resolve_left (sq_pos_of_pos hμ).ne'
  have hLow : ∃ t ∈ Icc a b, F t≤0 := by
    by_contra! h
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable a b)
      (fun t ht => h t (Ioo_subset_Icc_self ht)) hab
    rw [hZero] at hp
    exact (lt_irrefl _) hp
  have hHigh : ∃ t ∈ Icc a b, 0≤F t := by
    by_contra! h
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hF.neg.intervalIntegrable a b)
      (fun t ht => neg_pos.mpr (h t (Ioo_subset_Icc_self ht))) hab
    rw [intervalIntegral.integral_neg,hZero,neg_zero] at hp
    exact (lt_irrefl _) hp
  have hLip (t : ℝ) (ht : t ∈ Icc a b) : |F x-F t|≤2*(b-a) := by
    have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hDer y).hasDerivWithinAt) hD ht hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at he
    have hlen : |x-t|≤b-a :=
      abs_le.mpr ⟨by linarith only [hx.1,ht.2],by linarith only [hx.2,ht.1]⟩
    exact he.trans (mul_le_mul_of_nonneg_left hlen (by norm_num))
  obtain ⟨l,hl,hl₀⟩ := hLow
  obtain ⟨r,hr,hr₀⟩ := hHigh
  have h1 := (abs_le.mp (hLip l hl)).2
  have h2 := (abs_le.mp (hLip r hr)).1
  exact abs_le.mpr ⟨by linarith only [h2,hr₀],by linarith only [h1,hl₀]⟩

/-- On both shores of the seam and in every intact segment, the physical
profile has the same residual as its fitted copy in the lift. -/
theorem cutRefitValue_test_residual {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j)
    {x : ℝ} (hx : x ∈ testInterval j) (hcut : x ∉ range c) :
    |cutRefitValue μ j n c x-baseDatum x|≤2*testPeriod j := by
  let A := testLeft j
  let B := testRight j
  let T := testPeriod j
  let a := c 0
  let b := c (Fin.last n)
  let G := liftedTrial j
  let u := wrapRefit μ j b a
  have hAB : A+T=B := test_left_add_period j
  have ha : A<a := (hc 0).1
  have hb : b<B := (hc (Fin.last n)).2
  have hB : B<a+T := by linarith only [hAB,ha]
  have hw : b<a+T := hb.trans hB
  have hLen : a+T-b≤T := by
    have he : a≤b := hs.monotone (Fin.zero_le _)
    linarith only [he]
  by_cases hL : x<a
  · have hX := hx.1
    change A < x at hX
    have hX' : x+T ∈ Icc b (a+T) := ⟨by linarith only [hX,hb,hAB],by linarith only [hL]⟩
    have hU : |u.f (x+T)-G.f (x+T)|≤2*(a+T-b) := middleRefit_residual_le_length hμ hw j hX'
    have hEq : G.f (x+T)=baseDatum x+testTwist j := (lifted_datum_shift j (Ioo_subset_Icc_self hx)).1
    rw [hEq] at hU
    rw [cutRefitValue_left μ j n c hL]
    change |u.f (x+T)-testTwist j-baseDatum x|≤_
    have he : u.f (x+T)-testTwist j-baseDatum x=u.f (x+T)-(baseDatum x+testTwist j) := by ring
    rw [he]
    exact hU.trans (mul_le_mul_of_nonneg_left hLen (by norm_num))
  by_cases hR : b<x
  · have hX := hx.2
    change x<B at hX
    have hX' : x ∈ Icc b (a+T) := ⟨hR.le,hX.le.trans hB.le⟩
    have hU : |u.f x-G.f x|≤2*(a+T-b) := middleRefit_residual_le_length hμ hw j hX'
    have hEq : G.f x=baseDatum x := if_pos hX.le
    rw [hEq] at hU
    rw [cutRefitValue_right μ j n c hs.monotone hR]
    exact hU.trans (mul_le_mul_of_nonneg_left hLen (by norm_num))
  have h₀ : c 0<x := lt_of_le_of_ne (le_of_not_gt hL) (fun he => hcut ⟨0,he⟩)
  have h₁ : x<c (Fin.last n) := lt_of_le_of_ne (le_of_not_gt hR) (fun he => hcut ⟨Fin.last _,he.symm⟩)
  cases n with
  | zero =>
    exact (not_lt_of_ge h₀.le h₁).elim
  | succ n =>
    obtain ⟨i,hi,hj⟩ := exists_adjacent_bracket c x hcut h₀ h₁
    have hU := middleRefit_residual_le_length hμ (hi.trans hj) j ⟨hi.le,hj.le⟩
    have hEq : (liftedTrial j).f x=baseDatum x := if_pos hx.2.le
    rw [hEq] at hU
    rw [cutRefitValue_middle μ j (n+1) c hs.monotone i ⟨hi,hj⟩]
    have h1 := (hc i.castSucc).1
    have h2 := (hc i.succ).2
    change A < c i.castSucc at h1
    change c i.succ < B at h2
    have hLen' : c i.succ-c i.castSucc≤T := by linarith only [h1,h2,hAB]
    exact hU.trans (mul_le_mul_of_nonneg_left hLen' (by norm_num))

theorem verticalExtrusion_bounded_on_strip {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j)
    (z : Plane) (hz : z ∈ stripRegion (testInterval j) \ (verticalExtrusion μ j n c hs hc).cracks.cut) :
    |(verticalExtrusion μ j n c hs hc).fit z|≤5 := by
  let P := verticalExtrusion μ j n c hs hc
  obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
  have Hx : x ∈ testInterval j := hz.1.1
  have Hy : y ∈ Ioo (0:ℝ) 1 := hz.1.2
  have hcut : x ∉ range c := fun h => hz.2 ((verticalCracks_cut_iff c (testCuts_closed_square hc) hs.injective).mpr
    ⟨testInterval_subset_square j Hx,Hy,h⟩)
  have hres := cutRefitValue_test_residual hμ j n c hs hc Hx hcut
  have hG := baseDatum_bounded_in_unit (Ioo_subset_Icc_self (testInterval_subset_square j Hx))
  have hsum := abs_add_le (cutRefitValue μ j n c x-baseDatum x) (baseDatum x)
  rw [sub_add_cancel] at hsum
  change |cutRefitValue μ j n c x|≤5
  linarith only [hsum,hres,hG,testPeriod_le_one j]

/-- Actual fixed-datum strip energy of the localized extrusion is at most
the reference plus the already-verified datum error. No collar cutoff has
yet been performed in this comparison. -/
theorem exists_optimal_verticalExtrusion_fixedImage_upper (j : ℕ) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j),
      (∀ i, c i ∈ Ioo (center j-radius j) (center j+radius j)) ∧
      (verticalExtrusion (siteMu j) j n c hs hc).stripEnergy
        (testInterval j) (siteMu j) (2/siteMu j) fixedImage ≤
          ENNReal.ofReal (testReferenceCost (siteMu_pos j) j) + ENNReal.ofReal (128*siteDatumError j) := by
  obtain ⟨n,c,hs,hc,hLoc,_,hE⟩ := exists_optimal_verticalExtrusion j
  let P := verticalExtrusion (siteMu j) j n c hs hc
  have hB := verticalExtrusion_bounded_on_strip (siteMu_pos j) j n c hs hc
  have he := (P.site_strip_datum_stability j hB (2/siteMu j)).2
  change _ = _ at hE
  rw [hE] at he
  exact ⟨n,c,hs,hc,hLoc,he⟩

#print axioms middleRefit_residual_le_length
#print axioms verticalExtrusion_bounded_on_strip
#print axioms exists_optimal_verticalExtrusion_fixedImage_upper

end
end MumfordShah
