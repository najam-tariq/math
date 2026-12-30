import NT.Analysis.CrackSupport.SliceRefitComparison
import NT.Analysis.CrackSupport.StripTransportEstimate

open Set Filter MeasureTheory
open scoped Interval Topology ENNReal BigOperators

namespace MumfordShah
noncomputable section

def testInterval (j : ℕ) : Set ℝ := Ioo (testLeft j) (testRight j)

theorem testInterval_subset_square (j : ℕ) : testInterval j ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  change x ∈ Ioo (testLeft j) (testRight j) at hx
  obtain ⟨h₁,h₂⟩ := hx
  unfold testLeft at h₁
  unfold testRight at h₂
  unfold radius at h₁ h₂
  exact ⟨by linarith only [h₁,center_pos j],by linarith only [h₂,center_le j]⟩

def stripBaseImage (z : Plane) : ℝ := baseDatum (coordCLM 0 z)

theorem stripBaseImage_measurable : Measurable stripBaseImage :=
  baseDatum_continuous_refit.measurable.comp (coordCLM 0).continuous.measurable

def AdmissiblePair.horizontalCuts (P : AdmissiblePair) (j : ℕ) (y : ℝ) : Set ℝ :=
  {x ∈ testInterval j | point x y ∈ P.cracks.cut}

theorem AdmissiblePair.horizontalCuts_image (P : AdmissiblePair) (j : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) :
    P.horizontalCuts j y = coordCLM 0 ''
      ((stripRegion (testInterval j) ∩ P.cracks.cut) ∩ (coordCLM 1) ⁻¹' {y}) := by
  ext x
  constructor
  · intro hx
    exact ⟨point x y,⟨⟨⟨hx.1,hy⟩,hx.2⟩,rfl⟩,rfl⟩
  · rintro ⟨z,⟨⟨hz,hcr⟩,hyz⟩,hXZ⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := pointEquiv.surjective z
    change a=x at hXZ
    change b=y at hyz
    subst a
    subst b
    exact ⟨hz.1,hcr⟩

theorem AdmissiblePair.horizontalCutCount (P : AdmissiblePair) (j : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) :
    P.cracks.patchSectionCount (stripRegion (testInterval j)) 1 y =
      ((P.horizontalCuts j y).encard : ℝ≥0∞) := by
  unfold CrackSystem.patchSectionCount
  rw [P.horizontalCuts_image j hy]
  congr 1
  symm
  apply InjOn.encard_image
  rintro z ⟨_,hz⟩ w ⟨_,hw⟩ h
  obtain ⟨⟨a,b⟩,rfl⟩ := pointEquiv.surjective z
  obtain ⟨⟨c,d⟩,rfl⟩ := pointEquiv.surjective w
  change b=y at hz
  change d=y at hw
  change a=c at h
  subst c
  subst b
  subst d
  rfl

theorem AdmissiblePair.ae_horizontalCuts_finite (P : AdmissiblePair) (j : ℕ) :
    ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), (P.horizontalCuts j y).Finite := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (P.cracks.ae_finite_sections 1)] with y hy hf
  rw [P.horizontalCuts_image j hy]
  exact (hf.subset (fun _ hz => ⟨hz.1.2,hz.2⟩)).image _

theorem AdmissiblePair.horizontalBulk_ne_top (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) (z : Plane) :
    P.horizontalBulk μ g z ≠ ∞ := by
  unfold AdmissiblePair.horizontalBulk
  by_cases hz : z ∈ unitSquare \ P.cracks.cut
  · rw [indicator_of_mem hz]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  · simp [indicator_of_notMem hz]

theorem AdmissiblePair.horizontalBulk_toReal_intact (P : AdmissiblePair) (μ : ℝ)
    {z : Plane} (hz : z ∈ unitSquare \ P.cracks.cut) (g : Plane → ℝ) :
    (P.horizontalBulk μ g z).toReal =
      (P.horizontalDerivative z)^2+μ^2*(P.fit z-g z)^2 := by
  have hQ : 0 ≤ μ^2*(P.fit z-g z)^2 := by positivity
  rw [AdmissiblePair.horizontalBulk,indicator_of_mem hz,P.maskedFit_eq hz,
    ← ENNReal.ofReal_add (sq_nonneg _) hQ,ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) hQ)]

theorem AdmissiblePair.horizontalDerivative_sq_le (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) (z : Plane) :
    (P.horizontalDerivative z)^2 ≤ (P.horizontalBulk μ g z).toReal := by
  have he : ENNReal.ofReal ((P.horizontalDerivative z)^2) ≤ P.horizontalBulk μ g z := le_self_add
  have h := ENNReal.toReal_mono (P.horizontalBulk_ne_top μ g z) he
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h

/-- The chosen representation lists exactly the physical cut coordinates.
An uncut slice has the empty list; a nonempty one is strictly ordered. -/
def StripTrialChoice.representsCuts {j : ℕ} (p : StripTrialChoice j) (K : Set ℝ) : Prop :=
  match p with
  | none => K = ∅
  | some ⟨_,⟨c,_⟩⟩ => StrictMono c ∧ range c = K

set_option maxHeartbeats 1000000 in
/-- Refit the actual cut list of a twisted planar slice, preserving the
geometric cut price. The paid energy loss controls the square of the fit
error in the original, unlifted horizontal coordinate. -/
theorem AdmissiblePair.exists_horizontalSlice_refit (P : AdmissiblePair)
    {μ : ℝ} (hμ : 0<μ) (j : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) (hK : (P.horizontalCuts j y).Finite)
    (htw : FitHasTestTwist j (fun x => P.fit (point x y)))
    (hFin : P.horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y ≠ ∞) :
    ∃ q : StripTrialChoice j, q.representsCuts (P.horizontalCuts j y) ∧
      let E := fun x => (P.fit (point x y)-stripTrialRefit μ j q x)^2
      IntervalIntegrable E volume (testLeft j) (testRight j) ∧
        stripTrialCost μ j q + μ^2*(∫ x in testLeft j..testRight j, E x) ≤
          (P.horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y).toReal := by
  classical
  let a := testLeft j
  let b := testRight j
  let J := testInterval j
  let f (x : ℝ) := P.fit (point x y)
  let d (x : ℝ) := P.horizontalDerivative (point x y)
  let H (x : ℝ) := P.horizontalBulk μ stripBaseImage (point x y)
  let D (x : ℝ) := (H x).toReal
  let K := P.horizontalCuts j y
  let S := hK.toFinset
  have hab : a<b := test_left_lt_right j
  have hFin' : (∫⁻ x in J, H x) ≠ ∞ := by
    intro h
    apply hFin
    change (∫⁻ x in J, H x) + _ = ∞
    rw [h,top_add]
  have hm : Measurable (fun x => point x y) :=
    pointEquiv.measurable.comp (measurable_id.prodMk measurable_const)
  have hH : Measurable H := (P.horizontalBulk_measurable μ stripBaseImage_measurable).comp hm
  have hD : IntegrableOn D J := integrable_toReal_of_lintegral_ne_top hH.aemeasurable hFin'
  have hd : Measurable d := P.horizontalDerivative_measurable.comp hm
  have hdd : IntegrableOn (fun x => (d x)^2) J := by
    apply hD.mono' (hd.pow_const _).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact P.horizontalDerivative_sq_le μ stripBaseImage _
  have hdi : IntegrableOn d J := by
    have hJfin : volume J ≠ ∞ := by
      change volume (Ioo a b) ≠ ∞
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) J :=
      integrableOn_const hJfin
    apply (h1.add hdd).mono' hd.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    change ‖d x‖ ≤ 1+(d x)^2
    rw [Real.norm_eq_abs]
    nlinarith only [sq_nonneg (|d x|-1),sq_abs (d x)]
  have hI (g : ℝ → ℝ) (hg : IntegrableOn g J) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hg
  have hOf : ENNReal.ofReal (∫ x in a..b, D x) = ∫⁻ x in J, H x := by
    rw [intervalIntegral.integral_of_le hab.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ENNReal.ofReal (∫ x in J, D x) = ∫⁻ x in J, H x
    rw [ofReal_integral_eq_lintegral_ofReal hD (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    exact lintegral_congr fun x => ENNReal.ofReal_toReal (P.horizontalBulk_ne_top μ stripBaseImage (point x y))
  have h_intact (x : ℝ) (hx : x ∈ J \ K) : point x y ∈ unitSquare \ P.cracks.cut :=
    ⟨stripRegion_subset_square (testInterval_subset_square j) ⟨hx.1,hy⟩,fun h => hx.2 ⟨hx.1,h⟩⟩
  have hder (x : ℝ) (hx : x ∈ J \ K) : HasDerivAt f (d x) x :=
    P.horizontal_fit_hasDerivAt (h_intact x hx)
  have hval (x : ℝ) (hx : x ∈ J \ K) : D x = (d x)^2 + μ^2*(f x-baseDatum x)^2 :=
    P.horizontalBulk_toReal_intact μ (h_intact x hx) stripBaseImage
  have hcnt : P.cracks.patchSectionCount (stripRegion J) 1 y = (S.card : ℝ≥0∞) := by
    rw [P.horizontalCutCount j hy, hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  have hprice : 0≤2/μ := div_nonneg (by norm_num) hμ.le
  have henergy : P.horizontalSliceEnergy J μ (2/μ) stripBaseImage y =
      ENNReal.ofReal ((∫ x in a..b, D x) + (2/μ)*(S.card:ℝ)) := by
    rw [AdmissiblePair.horizontalSliceEnergy,hcnt,← hOf,
      ENNReal.ofReal_add (intervalIntegral.integral_nonneg_of_forall hab.le
        (fun _ => ENNReal.toReal_nonneg)) (mul_nonneg hprice (Nat.cast_nonneg _)),
      ENNReal.ofReal_mul hprice,ENNReal.ofReal_natCast]
  have hreal : (P.horizontalSliceEnergy J μ (2/μ) stripBaseImage y).toReal =
      (∫ x in a..b, D x) + (2/μ)*(S.card:ℝ) := by
    rw [henergy,ENNReal.toReal_ofReal (add_nonneg (intervalIntegral.integral_nonneg_of_forall hab.le
      (fun _ => ENNReal.toReal_nonneg)) (mul_nonneg hprice (Nat.cast_nonneg _)))]
  cases hC : S.card with
  | zero =>
    have hempty : K = ∅ := by
      have hs := Finset.card_eq_zero.mp hC
      refine hK.coe_toFinset.symm.trans ?_
      change (S : Set ℝ) = ∅
      simp [hs]
    have hbnd := refit_uncut_value_excess hμ j f d D (hI d hdi) (hI _ hdd)
      (fun x hx => hder x ⟨hx,by simp [hempty]⟩) (fun x hx => hval x ⟨hx,by simp [hempty]⟩) htw
    refine ⟨none,hempty,hbnd.1,?_⟩
    change _ ≤ (P.horizontalSliceEnergy J μ (2/μ) stripBaseImage y).toReal
    rw [hreal]
    simpa only [hC,Nat.cast_zero,mul_zero,add_zero,stripTrialCost,stripTrialRefit] using hbnd.2
  | succ n =>
    let c : Fin (n+1) → ℝ := S.orderEmbOfFin hC
    have hc : StrictMono c := (S.orderEmbOfFin hC).strictMono
    have hEq : range c = K := (Finset.range_orderEmbOfFin S hC).trans hK.coe_toFinset
    have hcK (i : Fin (n+1)) : c i ∈ K := hEq ▸ mem_range_self i
    have hcJ (i : Fin (n+1)) : c i ∈ J := (hcK i).1
    have hord : c ∈ orderedStripLists j n :=
      ⟨mem_pi.mpr (fun i _ => Ioo_subset_Icc_self (hcJ i)),hc.monotone⟩
    have hd' (x : ℝ) (hx : x ∈ J \ range c) : HasDerivAt f (d x) x := hder x (hEq ▸ hx)
    have hv' (x : ℝ) (hx : x ∈ J \ range c) : D x = (d x)^2 + μ^2*(f x-baseDatum x)^2 :=
      hval x (hEq ▸ hx)
    have hbnd := refit_partition_value_excess hμ j n c hc hcJ f d D (hI D hD) (hI d hdi) (hI _ hdd) hd' hv' htw
    refine ⟨some ⟨n,⟨c,hord⟩⟩,⟨hc,hEq⟩,hbnd.1,?_⟩
    change _ ≤ (P.horizontalSliceEnergy J μ (2/μ) stripBaseImage y).toReal
    rw [hreal]
    simpa only [hC,Nat.cast_succ,stripTrialCost,stripTrialRefit] using hbnd.2



/-- The compactly attained reference bounds each planar slice with the
prescribed twist and finitely many geometric intersections. -/
theorem AdmissiblePair.reference_le_horizontalSlice (P : AdmissiblePair)
    {μ : ℝ} (hμ : 0<μ) (j : ℕ) {p : StripTrialChoice j}
    (hp : ∀ q, stripTrialCost μ j p ≤ stripTrialCost μ j q) {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) (hK : (P.horizontalCuts j y).Finite)
    (htw : FitHasTestTwist j (fun x => P.fit (point x y))) :
    ENNReal.ofReal (stripTrialCost μ j p) ≤
      P.horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y := by
  by_cases h : P.horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y = ∞
  · rw [h]; exact le_top
  obtain ⟨q,_,_,hE⟩ := P.exists_horizontalSlice_refit hμ j hy hK htw h
  have hN : 0 ≤ μ^2*(∫ x in testLeft j..testRight j, (P.fit (point x y)-stripTrialRefit μ j q x)^2) :=
    mul_nonneg (sq_nonneg μ) (intervalIntegral.integral_nonneg_of_forall (test_left_lt_right j).le (fun _ => sq_nonneg _))
  rw [← ENNReal.ofReal_toReal h]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hp q,hN,hE]

#print axioms AdmissiblePair.exists_horizontalSlice_refit
#print axioms AdmissiblePair.horizontalCutCount
#print axioms AdmissiblePair.reference_le_horizontalSlice

/-- The reference cost is the actual attained refitted minimum, with a
distinct realizing list, or the uncut option. -/
def testReferenceChoice {μ : ℝ} (hμ : 0<μ) (j : ℕ) : StripTrialChoice j :=
  Classical.choose (stripTrialCost_attains_distinct hμ j)

def testReferenceCost {μ : ℝ} (hμ : 0<μ) (j : ℕ) : ℝ :=
  stripTrialCost μ j (testReferenceChoice hμ j)

theorem testReference_spec {μ : ℝ} (hμ : 0<μ) (j : ℕ) :
    (testReferenceChoice hμ j).distinct ∧ ∀ q, testReferenceCost hμ j ≤ stripTrialCost μ j q :=
  Classical.choose_spec (stripTrialCost_attains_distinct hμ j)

theorem stripTrialCost_nonneg {μ : ℝ} (hμ : 0<μ) (j : ℕ) (q : StripTrialChoice j) :
    0 ≤ stripTrialCost μ j q := by
  rcases q with _|⟨n,⟨c,_⟩⟩
  · change 0 ≤ uncutStripCost μ j
    apply intervalIntegral.integral_nonneg_of_forall (test_left_lt_right j).le
    intro t
    positivity
  · exact (mul_nonneg (div_nonneg (by norm_num) hμ.le) (by positivity)).trans
      (orderedStrip_penalty_le μ j n c)

theorem testReferenceCost_bounds {μ : ℝ} (hμ : 0<μ) (j : ℕ) :
    0 ≤ testReferenceCost hμ j ∧ testReferenceCost hμ j ≤ 4*testPeriod j :=
  ⟨stripTrialCost_nonneg hμ j _, ((testReference_spec hμ j).2 none).trans (uncutStripCost_le hμ j)⟩

theorem AdmissiblePair.ae_reference_le_horizontalSlice (P : AdmissiblePair)
    {μ : ℝ} (hμ : 0<μ) (j : ℕ)
    (hTw : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y))) :
    ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), ENNReal.ofReal (testReferenceCost hμ j) ≤
      P.horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,P.ae_horizontalCuts_finite j,hTw] with y hy hK ht
  exact P.reference_le_horizontalSlice hμ j (testReference_spec hμ j).2 hy hK ht

/-- The explicit reference supplies the horizontal lower bound needed by
the strip excess budget, so that bound is no longer a separate premise. -/
theorem AdmissiblePair.test_strip_excess_bounds (P : AdmissiblePair)
    {μ δ : ℝ} (hμ : 0<μ) (j : ℕ) (hδ : 0≤δ)
    (hTw : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y)))
    (hE : P.stripEnergy (testInterval j) μ (2/μ) stripBaseImage ≤ ENNReal.ofReal (testReferenceCost hμ j+δ)) :
    P.stripVerticalL2 (testInterval j) ≤ ENNReal.ofReal δ ∧
      P.cracks.patchTilt (stripRegion (testInterval j)) 1 ≤ ENNReal.ofReal (μ*δ/2) :=
  P.strip_excess_bounds measurableSet_Ioo (testInterval_subset_square j) hμ
    (testReferenceCost_bounds hμ j).1 hδ stripBaseImage_measurable
    (P.ae_reference_le_horizontalSlice hμ j hTw) hE

/-- The low-energy reference height now comes with its actual cut set and
value twist, and the transport error follows using the constructed minimum. -/
theorem AdmissiblePair.exists_test_transport_reference (P : AdmissiblePair)
    {μ δ κ M C : ℝ} (hμ : 0<μ) (j : ℕ) (hδ : 0≤δ) (hκ : δ<κ) (hM : 0≤M) (hC : 0≤C)
    (hTw : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y)))
    (hB : ∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z| ≤ M)
    (hE : P.stripEnergy (testInterval j) μ (2/μ) stripBaseImage ≤ ENNReal.ofReal (testReferenceCost hμ j+δ))
    (hCap : P.stripEnergy (testInterval j) μ (2/μ) stripBaseImage ≤ ENNReal.ofReal (2*C)) :
    ∃ y₀ ∈ Ioo (0:ℝ) 1, (P.horizontalCuts j y₀).Finite ∧
      FitHasTestTwist j (fun x => P.fit (point x y₀)) ∧
      P.horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y₀ ≤ ENNReal.ofReal (testReferenceCost hμ j+κ) ∧
      ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
        (∫⁻ x in testInterval j, ENNReal.ofReal |P.fit (point x y₁)-P.fit (point x y₀)|) ≤
          ENNReal.ofReal ((5/4+2*M*μ*(C+1/4))*Real.sqrt δ) := by
  have he := (testReferenceCost_bounds hμ j).1
  have hs := P.ae_reference_le_horizontalSlice hμ j hTw
  have ht := P.strip_transport_budget measurableSet_Ioo (testInterval_subset_square j) hμ he hδ hM hC
    stripBaseImage_measurable hB hs hE hCap
  obtain ⟨y,hy,⟨hK,htw,htr⟩,hLo⟩ :=
    P.exists_good_horizontal_slice measurableSet_Ioo (testInterval_subset_square j) he hδ hκ
      stripBaseImage_measurable hE ((P.ae_horizontalCuts_finite j).and (hTw.and ht))
  exact ⟨y,hy,hK,htw,hLo,htr⟩

#print axioms testReference_spec
#print axioms AdmissiblePair.test_strip_excess_bounds
#print axioms AdmissiblePair.exists_test_transport_reference

end
end MumfordShah
