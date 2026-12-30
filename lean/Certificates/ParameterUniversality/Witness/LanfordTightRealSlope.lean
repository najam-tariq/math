import Witness.LanfordRealReturnComparison
import Witness.LanfordRealGeometry

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Factoring one more coefficient off the real series on its
absolute convergence interval. -/
theorem lanfordSeries_split_first {u z : ℝ} {ν : ℕ→ℝ}
    (hν : Summable (fun n => |ν n|)) (hz : |z| ≤ 1) :
    lanfordSeries u ν z=u/10+z*lanfordSeries (10*ν 0) (fun n => ν (n+1)) z := by
  have hs : Summable (fun n => ν n*z^(n+1)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hν
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)
  have hh : (∑' n, ν (n+1)*z^(n+1+1))=z*(∑' n, ν (n+1)*z^(n+1)) := by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  unfold lanfordSeries
  rw [hs.tsum_eq_zero_add,hh,pow_one]
  ring

/-- Bounds for the first two nonconstant coefficients and the mass
left after they are removed. -/
theorem LanfordCoefficientEnclosure.first_two_bounds
    {u : ℝ} {ν : ℕ→ℝ} (H : LanfordCoefficientEnclosure u ν) :
    -(372:ℝ)/1000 ≤ ν 0 ∧ ν 0≤ -(369:ℝ)/1000 ∧
    -(106:ℝ)/1000 ≤ ν 1 ∧ ν 1≤ -(103:ℝ)/1000 ∧
    (∑' n, |ν (n+1)|)≤(163:ℝ)/1000 ∧
    (∑' n, |ν (n+2)|)≤(60:ℝ)/1000 := by
  have h (n : ℕ) : |ν n-lanfordCenterTail n|≤(6:ℝ)/10000 :=
    (H.summable_error.le_tsum n (fun _ _ => abs_nonneg _)).trans
      (by linarith only [H.norm_error,abs_nonneg (u-lanfordCenterU)])
  have ha := abs_le.mp (h 0)
  have hb := abs_le.mp (h 1)
  norm_num [lanfordCenterTail] at ha hb
  have h1l : -(372:ℝ)/1000 ≤ ν 0 := by linarith only [ha.1]
  have h1u : ν 0≤ -(369:ℝ)/1000 := by linarith only [ha.2]
  have h2l : -(106:ℝ)/1000 ≤ ν 1 := by linarith only [hb.1]
  have h2u : ν 1≤ -(103:ℝ)/1000 := by linarith only [hb.2]
  obtain ⟨_,_,hs,hMass⟩ := H.coarse
  have hs1 : Summable (fun n => |ν (n+1)|) := (summable_nat_add_iff 1).2 hs
  have hMass0 := hs.tsum_eq_zero_add
  have hMass1 := hs1.tsum_eq_zero_add
  have hMass0' : (∑' n, |ν (n+1)|)≤(163:ℝ)/1000 := by
    linarith only [hMass0,hMass,h1u,neg_le_abs (ν 0)]
  have hMass1' : (∑' n, |ν (n+2)|)≤(60:ℝ)/1000 := by
    have he : (∑' n, |ν (n+1)|)=|ν 1|+∑' n, |ν (n+2)| := by
      simpa only [Nat.reduceAdd,Nat.add_assoc] using hMass1
    linarith only [he,hMass0',h2u,neg_le_abs (ν 1)]
  exact ⟨h1l,h1u,h2l,h2u,hMass0',hMass1'⟩

theorem LanfordCoefficientEnclosure.series_tight_upper
    {u : ℝ} {ν : ℕ→ℝ} (H : LanfordCoefficientEnclosure u ν) {z : ℝ}
    (hz : |z|≤(2:ℝ)/5) : lanfordSeries u ν z≤(1575:ℝ)/1000 := by
  have ⟨h₁L,h₁U,_,_,hm,_⟩ := H.first_two_bounds
  obtain ⟨_,hu,hs,_⟩ := H.coarse
  have hs1 : Summable (fun n => |ν (n+1)|) := (summable_nat_add_iff 1).2 hs
  let K := lanfordSeries (10*ν 0) (fun n => ν (n+1))
  have hK : |K z|≤(4372:ℝ)/10000 := by
    have h := lanfordSeries_value_bound (u:=10*ν 0) hs1 hz
    rw [show (10*ν 0)/10=ν 0 by ring] at h
    have hn : |ν 0|≤(372:ℝ)/1000 := by
      rw [abs_of_nonpos (by linarith only [h₁U])]
      linarith only [h₁L]
    have hh := (abs_sub_le (K z) (ν 0) 0)
    dsimp only [K] at hh
    simp only [sub_zero] at hh
    linarith only [hh,hn,h,hm]
  rw [lanfordSeries_split_first hs (hz.trans (by norm_num))]
  have hh : |z*K z|≤((2:ℝ)/5)*((4372:ℝ)/10000) := by
    rw [abs_mul]
    exact mul_le_mul hz hK (abs_nonneg _) (by norm_num)
  linarith only [hu,hh,le_abs_self (z*K z)]

/-- The factored series has a negative derivative throughout the
needed real disk, with a definite gap from zero. -/
theorem LanfordCoefficientEnclosure.series_derivative_negative
    {u : ℝ} {ν : ℕ→ℝ} (H : LanfordCoefficientEnclosure u ν) {z : ℝ}
    (hz : |z|≤(2:ℝ)/5) : deriv (lanfordSeries u ν) z≤ -(1:ℝ)/4 := by
  have ⟨_,h₁U,h₂L,h₂U,_,hm⟩ := H.first_two_bounds
  obtain ⟨_,_,hs,_⟩ := H.coarse
  have hs1 : Summable (fun n => |ν (n+1)|) := (summable_nat_add_iff 1).2 hs
  have hs2 : Summable (fun n => |ν (n+2)|) := (summable_nat_add_iff 2).2 hs
  let K := lanfordSeries (10*ν 1) (fun n => ν (n+2))
  have hK : |K z|≤(13:ℝ)/100 := by
    have h := lanfordSeries_value_bound (u:=10*ν 1) hs2 hz
    rw [show (10*ν 1)/10=ν 1 by ring] at h
    have hn : |ν 1|≤(106:ℝ)/1000 := by
      rw [abs_of_nonpos (by linarith only [h₂U])]
      linarith only [h₂L]
    have hh := abs_sub_le (K z) (ν 1) 0
    dsimp only [K] at hh
    simp only [sub_zero] at hh
    linarith only [hh,hn,h,hm]
  have hKd : |deriv K z|≤(60:ℝ)/1000 :=
    (lanfordSeries_derivative_bound (u:=10*ν 1) hs2 hz).trans hm
  have hz' : |z| < 1 := hz.trans_lt (by norm_num)
  have hda : HasDerivAt K (deriv K z) z :=
    (lanfordSeries_analyticAt (u:=10*ν 1) hs2 hz').differentiableAt.hasDerivAt
  have hPoly : HasDerivAt (fun y => u/10+ν 0*y+y^2*K y)
      (ν 0+(2*z*K z+z^2*deriv K z)) z := by
    have hl := (hasDerivAt_const z (u/10)).add ((hasDerivAt_id z).const_mul (ν 0))
    have hq : HasDerivAt (fun y : ℝ => y^2) (2*z) z := by
      simpa using (hasDerivAt_id z).pow 2
    convert hl.add (hq.mul hda) using 1
    ring
  have hnear : ∀ᶠ w in 𝓝 z, |w| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hz'
  have hEq : (fun y => u/10+ν 0*y+y^2*K y) =ᶠ[𝓝 z] lanfordSeries u ν :=
    hnear.mono fun y hy => by
      rw [lanfordSeries_split_first hs hy.le,lanfordSeries_split_first hs1 hy.le,
        show (10*ν 0)/10=ν 0 by ring]
      change u/10+ν 0*y+y^2*K y=u/10+y*(ν 0+y*K y)
      ring
  rw [(hPoly.congr_of_eventuallyEq hEq.symm).deriv]
  have hL : |2*z*K z|≤((2:ℝ)*((2:ℝ)/5))*((13:ℝ)/100) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) hK (abs_nonneg _) (by norm_num)
  have hR : |z^2*deriv K z|≤(((2:ℝ)/5)^2)*((60:ℝ)/1000) := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz 2) hKd (abs_nonneg _) (by norm_num)
  linarith only [h₁U,hL,hR,le_abs_self (2*z*K z),le_abs_self (z^2*deriv K z)]

theorem lanfordSeries_taper_bound {u z : ℝ} {ν : ℕ→ℝ}
    (hν : Summable (fun n => |ν n|)) (hz : |z| ≤ 1) :
    |lanfordSeries u ν z-u/10|≤|z| *(∑' n, |ν n|) := by
  have hp (n : ℕ) : ‖ν n*z^(n+1)‖ ≤ |z| *|ν n| := by
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,pow_succ,mul_comm |z|]
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg z) hz (n:=n)) (abs_nonneg z)
    exact mul_le_mul_of_nonneg_left (h.trans_eq (one_mul _)) (abs_nonneg _)
  have hSum := hν.mul_left |z|
  have hs : Summable (fun n => ‖ν n*z^(n+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hSum
  have h := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hp hSum)
  rwa [tsum_mul_left,Real.norm_eq_abs,←show lanfordSeries u ν z-u/10=(∑' n, ν n*z^(n+1)) by
    unfold lanfordSeries; ring] at h

/-- The repaired ball gives a slope bound on each of the two
intervals used by the weak comparison. -/
theorem LanfordCoefficientEnclosure.raw_tight_slopes {u : ℝ} {ν : ℕ→ℝ}
    (H : LanfordCoefficientEnclosure u ν) {x : ℝ} (hx : |x| ≤ 1) :
    |deriv (lanfordRawMap u ν) x|≤(13:ℝ)/5 ∧
      (|x|≤(41:ℝ)/100 → |deriv (lanfordRawMap u ν) x|≤(13:ℝ)/10) := by
  have hPos (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      |deriv (lanfordRawMap u ν) y|≤(13:ℝ)/5 ∧
        (y≤(41:ℝ)/100 → |deriv (lanfordRawMap u ν) y|≤(13:ℝ)/10) := by
    let z := (y^2-1)/(5/2)
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hy2 : y^2 ≤ 1 := by nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy1),hy1]
    have hzEq : |z|=((2:ℝ)/5)*(1-y^2) := by
      dsimp only [z]
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy2) (by norm_num))]
      ring
    have hz : |z|≤(2:ℝ)/5 := by rw [hzEq]; linarith only [sq_nonneg y]
    obtain ⟨_,hU,hs,hm⟩ := H.coarse
    have hAbs := (lanfordSeries_taper_bound (u:=u) hs (hz.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hm.le (abs_nonneg z))
    rw [hzEq] at hAbs
    have hSer : lanfordSeries u ν z≤(14:ℝ)/10+((2128:ℝ)/10000)*(1-y^2) := by
      linarith only [(abs_le.mp hAbs).2,hU]
    have hDer := H.series_derivative_negative hz
    have hSD : 0≤ -deriv (lanfordRawMap u ν) y := by
      exact (mul_nonneg (by norm_num) hy0).trans (H.raw_slope hy)
    rw [abs_of_nonpos (neg_nonneg.mp hSD)]
    rw [(lanfordRawMap_hasDerivAt (u:=u) hs (hz.trans_lt (by norm_num))).deriv,neg_neg]
    change 2*y*lanfordSeries u ν z+y^2*((4/5)*y)*deriv (lanfordSeries u ν) z ≤ _ ∧ _
    have hTerm := mul_le_mul_of_nonneg_left hDer
      (by positivity : 0 ≤ y^2*((4/5:ℝ)*y))
    constructor
    · have hA := mul_le_mul_of_nonneg_left hSer (by positivity : 0 ≤ 2*y)
      have hB : 0≤((26:ℝ)/10)-((6256:ℝ)/10000)*y-((6256:ℝ)/10000)*y^2 :=
        by linarith only [hy1,hy2]
      nlinarith only [hA,hTerm,mul_nonneg (sub_nonneg.mpr hy1) hB]
    · intro hy41
      change 2*y*lanfordSeries u ν z+y^2*((4/5)*y)*deriv (lanfordSeries u ν) z≤(13:ℝ)/10
      have hs' := mul_le_mul_of_nonneg_left (H.series_tight_upper hz)
        (by positivity : 0 ≤ 2*y)
      have hp := mul_nonneg (sq_nonneg y) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/5) hy0)
      nlinarith only [hTerm,hs',hp,hy41]
  by_cases hs : 0 ≤ x
  · exact hPos x ⟨hs,(abs_le.mp hx).2⟩ |>.imp_right (fun h hsmall => h ((abs_le.mp hsmall).2))
  · have hh : -x∈Icc (0:ℝ) 1 := ⟨by linarith only [le_of_not_ge hs],
      by linarith only [(abs_le.mp hx).1]⟩
    have he := even_derivative_odd (lanfordRawMap_even u ν) x
    have hAbs : |deriv (lanfordRawMap u ν) (-x)|=|deriv (lanfordRawMap u ν) x| := by
      rw [he,abs_neg]
    obtain ⟨h1,h2⟩ := hPos (-x) hh
    rw [hAbs] at h1 h2
    exact ⟨h1,fun hsmall => h2 (by linarith only [(abs_le.mp hsmall).1])⟩

theorem LanfordCoefficientEnclosure.raw_comparison_slopes {u : ℝ} {ν : ℕ→ℝ}
    (H : LanfordCoefficientEnclosure u ν) :
    (∀ x y : ℝ, |x|≤(41:ℝ)/100 → |y|≤(41:ℝ)/100 →
      |lanfordRawMap u ν x-lanfordRawMap u ν y|≤((13:ℝ)/10)*|x-y|) ∧
    (∀ x∈Icc (-1:ℝ) 1, ∀ y∈Icc (-1:ℝ) 1,
      |lanfordRawMap u ν x-lanfordRawMap u ν y|≤((13:ℝ)/5)*|x-y|) := by
  have hDeriv (x : ℝ) (hx : |x| ≤ 1) : DifferentiableAt ℝ (lanfordRawMap u ν) x := by
    have hx2 : x^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hz : |(x^2-1)/(5/2)|<1 := by
      rw [abs_lt]
      constructor <;> linarith only [sq_nonneg x,hx2]
    exact (lanfordRawMap_hasDerivAt (u:=u) H.coarse.2.2.1 hz).differentiableAt
  constructor
  · intro x y hx hy
    let I := Icc (-((41:ℝ)/100)) ((41:ℝ)/100)
    have hz (z : ℝ) (h : z∈I) : |z|≤(41:ℝ)/100 := abs_le.mpr h
    have hr (z : ℝ) (h : z∈I) : |z| ≤ 1 := (hz z h).trans (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun z hz' => hDeriv z (hr z hz'))
      (fun z hz' => by rw [Real.norm_eq_abs]; exact (H.raw_tight_slopes (hr z hz')).2 (hz z hz'))
      (convex_Icc _ _) (abs_le.mp hy) (abs_le.mp hx)
    simpa only [Real.norm_eq_abs] using h
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun z hz => hDeriv z (abs_le.mpr hz))
      (fun z hz => by rw [Real.norm_eq_abs]; exact (H.raw_tight_slopes (abs_le.mpr hz)).1)
      (convex_Icc _ _) hy hx
    simpa only [Real.norm_eq_abs] using h

theorem lanford_real_comparison_slopes {p : WienerCoeffs}
    (h : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    let G := lanfordRealCoeffMap p
    (∀ x y : ℝ, |x|≤(41:ℝ)/100 → |y|≤(41:ℝ)/100 → |G x-G y|≤((13:ℝ)/10)*|x-y|) ∧
    (∀ x∈Icc (-1:ℝ) 1, ∀ y∈Icc (-1:ℝ) 1, |G x-G y|≤((13:ℝ)/5)*|x-y|) := by
  have hh := (lanford_enclosure_of_weighted_dist h).raw_comparison_slopes
  constructor
  · intro x y hx hy
    change |lanfordWienerRealMap (lanfordUnweight p) x-lanfordWienerRealMap (lanfordUnweight p) y| ≤ _
    rw [lanfordUnweight_real_old (hx.trans (by norm_num)),lanfordUnweight_real_old (hy.trans (by norm_num))]
    exact hh.1 x y hx hy
  · intro x hx y hy
    change |lanfordWienerRealMap (lanfordUnweight p) x-lanfordWienerRealMap (lanfordUnweight p) y| ≤ _
    rw [lanfordUnweight_real_old (abs_le.mpr hx),lanfordUnweight_real_old (abs_le.mpr hy)]
    exact hh.2 x hx y hy

theorem lanford_real_mapsTo_old_of_ball {p : WienerCoeffs}
    (h : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    MapsTo (lanfordRealCoeffMap p) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  intro x hx
  have hh := lanford_enclosure_of_weighted_dist h
  rw [show lanfordRealCoeffMap p x=lanfordRawMap (p 0) (fun n => p (n+1)) x from
    lanfordUnweight_real_old (abs_le.mpr hx)]
  have hx2 : x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  have hLo := hh.raw_lower (abs_le.mpr hx)
  have hZ : |(x^2-1)/(5/2)|≤(2:ℝ)/5 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg x,hx2]
  have hSer := (hh.series_bounds hZ).1
  refine ⟨by linarith only [hLo,hx2],?_⟩
  unfold lanfordRawMap
  linarith only [mul_nonneg (sq_nonneg x) (by linarith only [hSer] :
    0 ≤ lanfordSeries (p 0) (fun n => p (n+1)) ((x^2-1)/(5/2)))]

/-- Supremum-error comparison against a reference return in the
repaired coefficient ball, with slope assumptions discharged. -/
theorem lanford_real_weak_comparison_of_ball {p : WienerCoeffs} {F : ℝ→ℝ} {δ : ℝ}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hRp : lanfordWeightedReturn p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hF : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hFscale : (39:ℝ)/100≤|F 1|) (hFupper : |F 1|≤(41:ℝ)/100)
    (hNear : ∀ y∈Icc (-1:ℝ) 1, |F y-lanfordRealCoeffMap p y| ≤ δ)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    |normalizedRealReturn F x-normalizedRealReturn (lanfordRealCoeffMap p) x| ≤ 21*δ := by
  have hd := lanfordUnweight_domain_of_weighted_dist hp
  have ha := hd.scale_interval
  have hScale : lanfordRealCoeffMap p 1= -lanfordWienerScale (lanfordUnweight p) := by
    rw [lanfordRealCoeffMap_endpoint,lanfordWienerScale,lanfordUnweight_zero]
    ring
  obtain ⟨hi,ho⟩ := lanford_real_comparison_slopes hp
  have hGu : |lanfordRealCoeffMap p 1|≤(41:ℝ)/100 := by
    rw [hScale,abs_neg,abs_of_nonneg (by linarith only [ha.1])]
    exact ha.2.trans (by norm_num)
  have hGne : lanfordRealCoeffMap p 1≠0 := by
    rw [hScale]
    exact neg_ne_zero.mpr (ne_of_gt (by linarith only [ha.1]))
  have hRG : |normalizedRealReturn (lanfordRealCoeffMap p) x|≤1 := by
    rw [←lanfordWeightedReturn_real_intertwines hd (abs_le.mpr hx)]
    exact abs_le.mpr (lanford_real_mapsTo_old_of_ball hRp hx)
  exact normalizedRealReturn_weak_comparison hF (lanford_real_mapsTo_old_of_ball hp)
    hFscale hFupper hGu hGne hNear hi ho hx hRG

#print axioms LanfordCoefficientEnclosure.first_two_bounds
#print axioms LanfordCoefficientEnclosure.series_derivative_negative
#print axioms LanfordCoefficientEnclosure.series_tight_upper
#print axioms LanfordCoefficientEnclosure.raw_tight_slopes
#print axioms lanford_real_comparison_slopes
#print axioms lanford_real_mapsTo_old_of_ball
#print axioms lanford_real_weak_comparison_of_ball

end
end FeigenbaumTangency
