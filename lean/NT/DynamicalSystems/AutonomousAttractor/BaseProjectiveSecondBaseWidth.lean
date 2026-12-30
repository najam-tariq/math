import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripDirectional
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondOverlapGeometry

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- The second-strip phase derivative has the sign of the initial
sine slope at every point of the actual first higher component. -/
theorem secondStrip_phase_transverse (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel) {u : ℝ}
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    SecondOverlapOrbitControl b p M m L →
    u∈firstHigherArcLift b p M i →
    ∃ v, HasDerivAt (firstStripGraphDifference α a id (fun _ => τ) x y m) v u ∧
      (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc hu
  have hu' : (u:UnitAddCircle)∈firstHigherCritical b p M := hu.2
  have ha : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨u,hu.1,rfl⟩
  have hC := firstHigherCritical_subset_initial b p M hu'
  obtain ⟨v,hv,he⟩ := secondStrip_difference_directional b α hb hb₀
    (hasDerivAt_id u) (hasDerivAt_const u τ) hM hm hL hτ hx hy hc hu'
  simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at he
  have hInv : b⁻¹ ≤ (1/24:ℝ) := by rw [←one_div]; exact (div_le_iff₀ hb₀).mpr (by nlinarith)
  have he' : |v-BaseSine.slope (u:UnitAddCircle)| ≤ Real.pi/4 := by
    refine he.trans ?_
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hInv 2) (show 0 ≤ 2*Real.pi by positivity)
    nlinarith only [h,Real.pi_pos]
  have he'' := abs_le.mp he'
  have hd := initialBandRadius_pos_le hb
  have hs := initialArc_signed_cosine hd.1.le hd.2 hτ i ha
  have hS := firstCritical_explicit_phase_slope b τ hb hτ hC
  refine ⟨v,hv,?_⟩
  by_cases hi : i.2=true
  · rw [if_pos hi] at hs ⊢
    have hp : 0 ≤ BaseSine.slope (u:UnitAddCircle) := by rw [BaseSine.slope,hs]; positivity
    rw [abs_of_nonneg hp] at hS
    linarith only [hS,he''.1]
  · rw [if_neg hi] at hs ⊢
    have hp : BaseSine.slope (u:UnitAddCircle) ≤ 0 := by
      rw [BaseSine.slope,hs]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (Real.sqrt_nonneg _))
    rw [abs_of_nonpos hp] at hS
    linarith only [hS,he''.2]

theorem secondStrip_difference_oriented_expand (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := firstHigherArcLift b p M i
    let g := firstStripGraphDifference α a id (fun _ => τ) x y m
    SecondOverlapOrbitControl b p M m L →
      ∀ u∈S, ∀ v∈S, u ≤ v →
        Real.pi/4*(v-u) ≤ orientedStripDifference i (g v)-orientedStripDifference i (g u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := firstHigherArcLift b p M i
  let g := firstStripGraphDifference α a id (fun _ => τ) x y m
  let f (u : ℝ) := orientedStripDifference i (g u)
  intro hc
  have hd (u : ℝ) (hu : u∈S) : ∃ d, HasDerivAt f d u ∧ Real.pi/4 ≤ d := by
    obtain ⟨d,hd,hbound⟩ := secondStrip_phase_transverse b α τ hb hτ hM hm hL i hx hy hc hu
    change HasDerivAt g d u at hd
    by_cases hi : i.2=true
    · exact ⟨d,by simpa only [f,orientedStripDifference,if_pos hi] using hd,
        by simpa only [if_pos hi] using hbound⟩
    · have hh' : d ≤ -Real.pi/4 := by simpa only [if_neg hi] using hbound
      exact ⟨-d,by simpa only [f,orientedStripDifference,if_neg hi,Pi.neg_apply] using hd.neg,
        by linarith only [hh']⟩
  have hS : Convex ℝ S := by
    have hs := (firstHigherArcLift_eq_Ioo b α τ hb hτ hM hc.initial i).1
    change S=Ioo (sInf S) (sSup S) at hs
    rw [hs]
    exact convex_Ioo _ _
  exact hS.mul_sub_le_image_sub_of_le_deriv (f := f) (C := Real.pi/4)
    (fun u hu => (hd u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.deriv.symm ▸
      (hd u (interior_subset hu)).choose_spec.2)

theorem criticalStripCurves_in_strip (b α τ : ℝ) (a : Pos)
    (J : Set UnitAddCircle) {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : (u:UnitAddCircle)∈J)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let p : Parameter := (α,a,τ)
    ((u:UnitAddCircle)+(α:UnitAddCircle),firstForwardStripCurve α a id (fun _ => τ) x m u)
      ∈ criticalForwardStrip b p J m ∧
    ((u:UnitAddCircle)+(α:UnitAddCircle),firstBackwardStripCurve α a id (fun _ => τ) y m u)
      ∈ criticalBackwardStrip b p J m := by
  let p : Parameter := (α,a,τ)
  let θ := (u:UnitAddCircle)
  let ω := (α:UnitAddCircle)
  constructor
  · refine ⟨forwardPhaseSeed p m θ x,forwardPhaseSeed_mem b p _ m hu hx,Prod.ext ?_ ?_⟩
    · rw [baseReturn_first_iterate]
      change θ-(m-1) • ω+m • ω=θ+ω
      have hω : (m-1) • ω+ω=m • ω := calc
        _ = (m-1) • ω+(1:ℕ) • ω := by rw [one_nsmul]
        _ = _ := by rw [← add_nsmul,show m-1+1=m by omega]
      rw [← hω,← add_assoc,sub_add_cancel]
    · exact (forwardStripCurve_eq_iterate α a τ x m u).symm
  · refine ⟨backwardPhaseSeed p m θ y,backwardPhaseSeed_mem b p _ m hu hy,Prod.ext ?_ ?_⟩
    · rw [baseReturn_symm_first_iterate]
      change θ+(m+1) • ω-m • ω=θ+ω
      rw [succ_nsmul]
      abel
    · exact (backwardStripCurve_eq_iterate α a τ y m u).symm

theorem secondStripCurves_in_strip (b α τ : ℝ) (a : Pos)
    {M m : ℕ} (hm : 0 < m) {u : ℝ} (hu : (u:UnitAddCircle)∈firstHigherCritical b (α,a,τ) M)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let p : Parameter := (α,a,τ)
    let J := firstHigherCritical b p M
    ((u:UnitAddCircle)+(α:UnitAddCircle),firstForwardStripCurve α a id (fun _ => τ) x m u)
      ∈ criticalForwardStrip b p J m ∧
    ((u:UnitAddCircle)+(α:UnitAddCircle),firstBackwardStripCurve α a id (fun _ => τ) y m u)
      ∈ criticalBackwardStrip b p J m :=
  criticalStripCurves_in_strip b α τ a _ hm hu hx hy

private theorem secondStrip_difference_bound_on_overlap (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {u : ℝ} :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    SecondOverlapOrbitControl b p M m L →
    (u:UnitAddCircle)∈secondHigherCritical b p M m →
    |firstStripGraphDifference α a id (fun _ => τ) x y m u| ≤ (b⁻¹)^(m/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := firstHigherCritical b p M
  let f := firstForwardStripCurve α a id (fun _ => τ) x m u
  let g := firstBackwardStripCurve α a id (fun _ => τ) y m u
  intro hc hu
  have hu₁ : (u:UnitAddCircle)∈J := secondHigherCritical_subset_first b p M m hu
  have hu₀ := firstHigherCritical_subset_initial b p M hu₁
  have hstrip := secondStripCurves_in_strip b α τ a (by omega : 0 < m) hu₁ hx hy
  obtain ⟨z,hz,he⟩ := interior_subset hu
  let w := baseReturn p z
  have hw : w∈criticalForwardStrip b p J m ∩ criticalBackwardStrip b p J m := by
    rw [criticalStrips_inter_eq_image_overlap b p J (by omega : 0 < m)]
    exact ⟨z,hz,rfl⟩
  have hphase : w.1=(u:UnitAddCircle)+(α:UnitAddCircle) := congrArg (· + (α:UnitAddCircle)) he
  obtain ⟨hWF,hWB⟩ := secondStrips_exponential_fiber_width b α τ hb hspace htime hc
  have hfd := hWF _ hstrip.1 w hw.1 hphase.symm
  have hgd := hWB _ hstrip.2 w hw.2 hphase.symm
  have hx' : forwardSplitFiber p M m (u:UnitAddCircle) x∈firstContracting b :=
    (hc.forward _ (forwardPhaseSeed_mem b p _ m hu₁ hx)).1 (m-M) ⟨le_rfl,by omega⟩
  have hy' : backwardSplitFiber p M m (u:UnitAddCircle) y∈firstExpanding b :=
    (hc.backward _ (backwardPhaseSeed_mem b p _ m hu₁ hy)).1 (m-M) ⟨le_rfl,by omega⟩
  have hf₀ : dist f 0 < 1/4 := by
    change dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4
    rw [(secondStripCurves_factor α a τ hM hm.le u x y).1]
    exact firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx' hM hτ hu₀ hc.initial
  have hg₀ : dist g 0 < 1/4 := by
    change dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4
    rw [(secondStripCurves_factor α a τ hM hm.le u x y).2]
    exact firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy' M hu₀ hc.initial
  have hwBand := firstOverlap_pre_post_bands b hb₀ (by linarith) α τ M hM hc.initial z (hc.nested hz)
  have hw₀ : dist w.2 0 < 1/4 :=
    (firstExpanding_dist_zero b hb₀ hwBand.2.2.2).trans_lt (firstStripAngleSize_lt_quarter hb)
  change |smallAngleLift f-smallAngleLift g| ≤ _
  rw [show smallAngleLift f-smallAngleLift g =
    (smallAngleLift f-smallAngleLift w.2)-(smallAngleLift g-smallAngleLift w.2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [smallAngleLift_dist_eq hf₀ hw₀,smallAngleLift_dist_eq hg₀ hw₀]
  exact (add_le_add hfd hgd).trans_eq (by ring)

/-- The exponential base width holds in each original critical arc,
without any hypothesis about the second region's connectivity. -/
theorem secondHigherCritical_exponential_base_width (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    ∀ s∈secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i,
    ∀ t∈secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i,
      dist s t ≤ (8/Real.pi)*(b⁻¹)^(m/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := firstHigherArcLift b p M i
  let a := p.2.1
  let x : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)
  let y : UnitAddCircle := 0
  let g := firstStripGraphDifference α a id (fun _ => τ) x y m
  have hx : x∈firstContracting b := interior_subset (firstContracting_half_interior b (by linarith))
  have hy : y∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb₀)
  intro hc s hs t ht
  obtain ⟨hs,hsi⟩ := hs
  obtain ⟨ht,hti⟩ := ht
  obtain ⟨u,hu,rfl⟩ := hsi
  obtain ⟨v,hv,rfl⟩ := hti
  have huS : u∈S := ⟨hu,secondHigherCritical_subset_first b p M m hs⟩
  have hvS : v∈S := ⟨hv,secondHigherCritical_subset_first b p M m ht⟩
  have hspace' : 7*(M+2) ≤ L := by omega
  have hdiff := secondStrip_difference_oriented_expand b α τ hb hτ hM hm hspace' i hx hy hc
  have hb₁ : |g u| ≤ (b⁻¹)^(m/2) :=
    secondStrip_difference_bound_on_overlap b α τ hb hτ hM hm hspace htime hx hy hc hs
  have hb₂ : |g v| ≤ (b⁻¹)^(m/2) :=
    secondStrip_difference_bound_on_overlap b α τ hb hτ hM hm hspace htime hx hy hc ht
  have hd (z : ℝ) : |orientedStripDifference i z|=|z| := by
    unfold orientedStripDifference
    split
    · rfl
    · exact abs_neg _
  have hpair (u' v' : ℝ) (hu' : u'∈S) (hv' : v'∈S) (horder : u' ≤ v')
      (hb₁' : |g u'| ≤ (b⁻¹)^(m/2)) (hb₂' : |g v'| ≤ (b⁻¹)^(m/2)) :
      Real.pi/4*(v'-u') ≤ 2*(b⁻¹)^(m/2) := by
    have h := hdiff u' hu' v' hv' horder
    change Real.pi/4*(v'-u') ≤ orientedStripDifference i (g v')-orientedStripDifference i (g u') at h
    refine h.trans ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
    rw [hd,hd]
    exact (add_le_add hb₂' hb₁').trans_eq (by ring)
  have habs : Real.pi/4*|u-v| ≤ 2*(b⁻¹)^(m/2) := by
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hpair v u hvS huS h hb₂ hb₁
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hpair u v huS hvS h hb₁ hb₂
  refine (circle_dist_le_lift_dist u v).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
  linarith only [habs]

/-- A common open positive-measure set carries the real second
crossings, their exponential base width, and their signed slope. -/
theorem concrete_secondHigher_base_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (V : Set ℝ), M < m ∧ IsOpen V ∧
        0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          ∀ i : InitialArcLabel,
            let S := secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i
            S.Nonempty ∧ (∀ s∈S, ∀ t∈S, dist s t ≤ (8/Real.pi)*(b⁻¹)^(m/2)) ∧
            ∀ u∈firstHigherArcLift b p M i,
              ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
                ∃ v, HasDerivAt (firstStripGraphDifference α p.2.1 id (fun _ => τ) x y m) v u ∧
                  (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  obtain ⟨B,hB,h⟩ := concrete_secondStrips_width σ hσ M L K hM hspace hK
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,V,hm,htime,hVo,hV,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,V,hm,hVo,hV,hsub,?_⟩
  intro τ hτ
  dsimp only
  intro i
  obtain ⟨hc,_,_⟩ := hgeo τ hτ
  have hwin : τ∈initialTwistWindow := Ioo_subset_Icc_self (hsub hτ)
  have hspace' : 7*(M+2) ≤ L := by omega
  exact ⟨secondHigherCritical_meets_first_component b α τ hb' hwin hM hm hc.initial i hc,
    secondHigherCritical_exponential_base_width b α τ hb' hwin hM hm hspace htime i hc,
    fun u hu x hx y hy => secondStrip_phase_transverse b α τ hb' hwin hM hm hspace' i hx hy hc hu⟩

#print axioms secondStrip_phase_transverse
#print axioms secondStrip_difference_oriented_expand
#print axioms secondHigherCritical_exponential_base_width
#print axioms concrete_secondHigher_base_geometry

end
end AutonomousStrange.BaseProjective
