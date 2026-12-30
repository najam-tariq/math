import NT.Analysis.CrackSupport.BumpCutExistence

open Set MeasureTheory Filter
open scoped ENNReal Interval

namespace MumfordShah
noncomputable section

/-- The full window bound for a weak fit: only continuity of its value,
interior differentiability, and integrability of slope and slope square
on the window are used. -/
theorem LocalCutProfile.weak_window_energy {v : ℝ → ℝ} {μ c ε : ℝ}
    (hμ : 0<μ) (hε : 0<ε) (hsmall : 256*ε*μ^2≤1)
    (Q : LocalCutProfile v μ c)
    (u : SegmentFit (c-1/(16*μ)) (c+1/(16*μ)))
    (hclose : (∫ t in c-1/(16*μ)..c, |u.f t-Q.L.f t|) +
        (∫ t in c..c+1/(16*μ), |u.f t-Q.R.f t|) ≤ ε) :
    |Q.R.f c-Q.L.f c|^3/(128*ε) ≤ ∫ t in c-1/(16*μ)..c+1/(16*μ), (u.d t)^2 := by
  let d := 1/(16*μ)
  let J := |Q.R.f c-Q.L.f c|
  let w := 16*ε/J
  have hd : 0<d := by dsimp [d]; positivity
  have hJ : 0<J := (by positivity : 0<1/μ).trans_le Q.jump
  have hw : 0<w := by dsimp [w]; positivity
  have hwd : w≤d := by
    have h1 : 1 ≤ μ*J := by
      have hz := mul_le_mul_of_nonneg_left Q.jump hμ.le
      rw [mul_one_div,div_self hμ.ne'] at hz
      exact hz
    dsimp [w,d]
    apply (div_le_div_iff₀ hJ (by positivity)).mpr
    have h2 := mul_le_mul_of_nonneg_left (hsmall.trans h1) (by positivity : 0≤μ⁻¹)
    field_simp [hμ.ne'] at h2
    nlinarith only [h2]
  have hwJ : w≤J/16 := hwd.trans (by
    rw [show d=(1/μ)/16 by unfold d; ring]
    exact div_le_div_of_nonneg_right Q.jump (by norm_num))
  have hεw : ε=w*J/16 := by dsimp [w]; field_simp [hJ.ne']
  have ha : c-d≤c-w := by linarith only [hwd]
  have hb : c+w≤c+d := by linarith only [hwd]
  have hca : c-w≤c := by linarith only [hw]
  have hcb : c≤c+w := by linarith only [hw]
  have hWide : c-d≤c+d := by linarith only [hd]
  let f := u.restrict hWide ha (hca.trans hcb) hb
  have hLc : IntervalIntegrable (fun x => |u.f x-Q.L.f x|) volume (c-d) c :=
    (((u.cont.mono (Icc_subset_Icc le_rfl (by linarith only [hd]))).sub
      Q.L.continuous.continuousOn).abs).intervalIntegrable_of_Icc (by linarith only [hd])
  have hRc : IntervalIntegrable (fun x => |u.f x-Q.R.f x|) volume c (c+d) :=
    (((u.cont.mono (Icc_subset_Icc (by linarith only [hd]) le_rfl)).sub
      Q.R.continuous.continuousOn).abs).intervalIntegrable_of_Icc (by linarith only [hd])
  have hIL := intervalIntegral.integral_mono_interval (μ := volume) ha hca le_rfl
    (Eventually.of_forall (fun x => abs_nonneg (u.f x-Q.L.f x))) hLc
  have hIR := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hcb hb
    (Eventually.of_forall (fun x => abs_nonneg (u.f x-Q.R.f x))) hRc
  have hclose' : (∫ t in c-w..c, |f.f t-Q.L.f t|) +
      (∫ t in c..c+w, |f.f t-Q.R.f t|) ≤ ε := (add_le_add hIL hIR).trans hclose
  have hB := jump_bridge_energy_weak hw hJ hεw hwJ rfl f Q.L.continuous Q.R.continuous
    (fun x hx => Q.left_trace_bound hμ ⟨ha.trans hx.1,hx.2⟩)
    (fun x hx => Q.right_trace_bound hμ ⟨hx.1,hx.2.trans hb⟩) hclose'
  exact hB.trans (intervalIntegral.integral_mono_interval (μ := volume) ha
    (hca.trans hcb) hb (Eventually.of_forall fun _ => sq_nonneg _) u.sq_int)

/-- Pick the original fit on a closed horizontal window. Its finite
horizontal derivative energy supplies the two weak integrability fields. -/
theorem AdmissiblePair.horizontal_window_integrable (P : AdmissiblePair)
    {J : Set ℝ} {a b y : ℝ} (hab : a≤b) (hsub : Icc a b ⊆ J)
    (hfin : (∫⁻ t in J, ENNReal.ofReal ((P.horizontalDerivative (point t y))^2)) ≠ ∞) :
    IntervalIntegrable (fun t => P.horizontalDerivative (point t y)) volume a b ∧
      IntervalIntegrable (fun t => (P.horizontalDerivative (point t y))^2) volume a b := by
  let d (t : ℝ) := P.horizontalDerivative (point t y)
  have hm : Measurable d := P.horizontalDerivative_measurable.comp
    (pointEquiv.measurable.comp (measurable_id.prodMk measurable_const))
  have htop : (∫⁻ t in Icc a b, ENNReal.ofReal ((d t)^2)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set hsub)
  have hSq : IntegrableOn (fun t => (d t)^2) (Icc a b) :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun t => sq_nonneg (d t))).mp htop
  have hOne : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc a b) := integrableOn_const
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hD : IntegrableOn d (Icc a b) := by
    apply (hOne.add hSq).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖d t‖ ≤ 1+(d t)^2
    rw [Real.norm_eq_abs]
    nlinarith only [sq_nonneg (|d t|-1),sq_abs (d t)]
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hD,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hSq⟩

/-- Continuous interval representatives give the same L¹ cost as the
transported slice on the open interval; values assigned at its endpoints
have zero real volume. -/
theorem interval_abs_to_lintegral_profile {a b : ℝ} (hab : a≤b) {f g v : ℝ → ℝ}
    (hF : ContinuousOn f (Icc a b)) (hG : ContinuousOn g (Icc a b))
    (he : EqOn v g (Ioo a b)) :
    ENNReal.ofReal (∫ t in a..b, |f t-g t|) =
      ∫⁻ t in Ioo a b, ENNReal.ofReal |f t-v t| := by
  have hi := ((hF.sub hG).abs).intervalIntegrable_of_Icc (μ := volume) hab
  have hIo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi
  rw [intervalIntegral.integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hIo (Eventually.of_forall fun _ => abs_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [he ht]

theorem test_refit_window_subset {j : ℕ} {c : ℝ}
    (hc : c ∈ Ioo (center j-radius j) (center j+radius j)) :
    Icc (c-1/(16*siteMu j)) (c+1/(16*siteMu j)) ⊆
      Ioo (center j-2*radius j) (center j+2*radius j) := by
  have hD : 1/(16*siteMu j) ≤ radius j := by
    apply (div_le_iff₀ (by have h := siteMu_pos j; positivity)).mpr
    have hh := siteMu_radius j
    nlinarith only [hh,dyadic_site_lower j]
  intro x hx
  exact ⟨by linarith only [hx.1,hc.1,hD],by linarith only [hx.2,hc.2,hD]⟩

def AdmissiblePair.AvoidsSiteNotch (P : AdmissiblePair) (j : ℕ) : Prop :=
  ∀ ⦃x y : ℝ⦄, |x-center j|<2*radius j → |y-1/2|<siteH j → point x y ∉ P.cracks.cut

theorem AdmissiblePair.avoidsSiteNotch_of_supported (P : AdmissiblePair)
    (hs : SupportedIncludingEquality fixedImage 1 P) (j : ℕ) : P.AvoidsSiteNotch j :=
  fun _ _ hx hy => supported_pair_avoids_notch_and_buffers hs j (Or.inl ⟨hx,hy⟩)

set_option maxHeartbeats 850000 in
/-- For an actual horizontal slice through the open notch, the transported
jump forces the weak displacement bound. A slice with infinite horizontal
Dirichlet energy satisfies the result directly. -/
theorem AdmissiblePair.notch_horizontalDirichlet_lower (P : AdmissiblePair)
    (j : ℕ) {c y ε : ℝ} {v : ℝ → ℝ} (Q : LocalCutProfile v (siteMu j) c)
    (hc : c ∈ Ioo (center j-radius j) (center j+radius j))
    (hy : y ∈ Ioo (0:ℝ) 1) (hyN : |y-1/2|<siteH j)
    (hN : P.AvoidsSiteNotch j)
    (hε : 0<ε) (hsmall : 256*ε*(siteMu j)^2≤1)
    (hT : (∫⁻ x in testInterval j, ENNReal.ofReal |P.fit (point x y)-v x|) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal ((1/siteMu j)^3/(128*ε)) ≤
      ∫⁻ x in testInterval j, ENNReal.ofReal ((P.horizontalDerivative (point x y))^2) := by
  let μ := siteMu j
  let d := 1/(16*μ)
  let f (t : ℝ) := P.fit (point t y)
  let D (t : ℝ) := P.horizontalDerivative (point t y)
  let E (t : ℝ) := ENNReal.ofReal |f t-v t|
  let a := c-d
  let b := c+d
  have hμ : 0<μ := siteMu_pos j
  have hd : 0<d := by dsimp [d]; positivity
  have hac : a<c := by dsimp [a]; linarith only [hd]
  have hcb : c<b := by dsimp [b]; linarith only [hd]
  have hab := hac.trans hcb
  change ENNReal.ofReal ((1/μ)^3/(128*ε)) ≤ ∫⁻ x in testInterval j, ENNReal.ofReal ((D x)^2)
  by_cases hfin : (∫⁻ x in testInterval j, ENNReal.ofReal ((D x)^2)) = ∞
  · rw [hfin]; exact le_top
  have hW : Icc a b ⊆ Ioo (center j-2*radius j) (center j+2*radius j) := test_refit_window_subset hc
  have hJ : Icc a b ⊆ testInterval j := by
    intro x hx
    have h := hW hx
    change x ∈ Ioo (testLeft j) (testRight j)
    unfold testLeft testRight
    exact ⟨by linarith only [h.1,radius_pos j],by linarith only [h.2,radius_pos j]⟩
  have hI (t : ℝ) (ht : t ∈ Icc a b) : point t y ∈ unitSquare \ P.cracks.cut := by
    refine ⟨stripRegion_subset_square (testInterval_subset_square j) ⟨hJ ht,hy⟩,?_⟩
    have h := hW ht
    apply hN _ hyN
    exact abs_lt.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hf : ∀ t ∈ Icc a b, HasDerivAt f (D t) t :=
    fun t ht => P.horizontal_fit_hasDerivAt (hI t ht)
  obtain ⟨hD,hS⟩ := P.horizontal_window_integrable hab.le hJ hfin
  let u : SegmentFit a b :=
    ⟨f,D,fun t ht => (hf t ht).continuousAt.continuousWithinAt,
     fun t ht => hf t (Ioo_subset_Icc_self ht),hD,hS⟩
  have hEqL : EqOn v Q.L.f (Ioo a c) := by
    intro t ht
    apply Q.sameLeft
    have ha' : Q.a ≤ a := by dsimp [a,d]; linarith only [Q.leftSpace]
    exact ⟨ha'.trans_lt ht.1,ht.2⟩
  have hEqR : EqOn v Q.R.f (Ioo c b) := by
    intro t ht
    apply Q.sameRight
    have hb' : b ≤ Q.b := by dsimp [b,d]; linarith only [Q.rightSpace]
    exact ⟨ht.1,ht.2.trans_le hb'⟩
  have hL : ENNReal.ofReal (∫ x in a..c, |f x-Q.L.f x|) = ∫⁻ x in Ioo a c, E x :=
    interval_abs_to_lintegral_profile hac.le (u.cont.mono (Icc_subset_Icc le_rfl hcb.le))
      Q.L.continuous.continuousOn hEqL
  have hR : ENNReal.ofReal (∫ x in c..b, |f x-Q.R.f x|) = ∫⁻ x in Ioo c b, E x :=
    interval_abs_to_lintegral_profile hcb.le (u.cont.mono (Icc_subset_Icc hac.le le_rfl))
      Q.R.continuous.continuousOn hEqR
  have hDisj : Disjoint (Ioo a c) (Ioo c b) := Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2.le) hy.1
  have hSub : Ioo a c ∪ Ioo c b ⊆ testInterval j := by
    intro x hx
    apply hJ
    rcases hx with h|h
    · exact ⟨h.1.le,h.2.le.trans hcb.le⟩
    · exact ⟨hac.le.trans h.1.le,h.2.le⟩
  have hclose : (∫ x in a..c, |f x-Q.L.f x|) + (∫ x in c..b, |f x-Q.R.f x|) ≤ ε := by
    have hL0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) hac.le (fun x => abs_nonneg (f x-Q.L.f x))
    have hR0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) hcb.le (fun x => abs_nonneg (f x-Q.R.f x))
    apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    rw [ENNReal.ofReal_add hL0 hR0,hL,hR,← lintegral_union measurableSet_Ioo hDisj]
    exact (lintegral_mono_set hSub).trans hT
  have hB := Q.weak_window_energy hμ hε hsmall u hclose
  have hDir : ENNReal.ofReal (∫ t in a..b, (D t)^2) = ∫⁻ t in Ioo a b, ENNReal.ofReal ((D t)^2) := by
    rw [intervalIntegral.integral_of_le hab.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hS)
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hPow : (1/μ)^3 ≤ |Q.R.f c-Q.L.f c|^3 :=
    pow_le_pow_left₀ (by positivity) Q.jump 3
  have hlow : (1/μ)^3/(128*ε) ≤ ∫ t in a..b, (D t)^2 :=
    (div_le_div_of_nonneg_right hPow (by positivity)).trans hB
  exact ((ENNReal.ofReal_le_ofReal hlow).trans_eq hDir).trans
    (lintegral_mono_set (Ioo_subset_Icc_self.trans hJ))

#print axioms LocalCutProfile.weak_window_energy
#print axioms AdmissiblePair.notch_horizontalDirichlet_lower

end
end MumfordShah
