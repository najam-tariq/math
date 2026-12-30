import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthStripDirectional

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- The fourth-strip phase derivative has the sign of the initial
sine slope at every point of the actual third higher component. -/
theorem fourthStrip_phase_transverse (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) {u : ℝ}
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    u∈thirdHigherArcLift b p M m n i →
    ∃ v, HasDerivAt (firstStripGraphDifference α a id (fun _ => τ) x y q) v u ∧
      (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc hu
  have hu' : (u:UnitAddCircle)∈thirdHigherCritical b p M m n := hu.2
  have ha : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨u,hu.1.1.1,rfl⟩
  have hC := firstHigherCritical_subset_initial b p M (secondHigherCritical_subset_first b p M m
    (thirdHigherCritical_subset_second b p M m n hu'))
  obtain ⟨v,hv,he⟩ := fourthStrip_difference_directional b α hb hb₀
    (hasDerivAt_id u) (hasDerivAt_const u τ) hM hm hn hq hL hH hQ hτ hx hy hc hu'
  simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at he
  have hInv : b⁻¹ ≤ (1/24:ℝ) := by rw [←one_div]; exact (div_le_iff₀ hb₀).mpr (by linarith only [hb])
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

theorem fourthStrip_difference_oriented_expand (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := thirdHigherArcLift b p M m n i
    let g := firstStripGraphDifference α a id (fun _ => τ) x y q
    FourthOverlapOrbitControl b p M m n q L H Q →
      ∀ u∈S, ∀ v∈S, u ≤ v →
        Real.pi/4*(v-u) ≤ orientedStripDifference i (g v)-orientedStripDifference i (g u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := thirdHigherArcLift b p M m n i
  let g := firstStripGraphDifference α a id (fun _ => τ) x y q
  let f (u : ℝ) := orientedStripDifference i (g u)
  intro hc
  have hd (u : ℝ) (hu : u∈S) : ∃ d, HasDerivAt f d u ∧ Real.pi/4 ≤ d := by
    obtain ⟨d,hd,hbound⟩ := fourthStrip_phase_transverse b α τ hb hτ hM hm hn hq hL hH hQ i hx hy hc hu
    change HasDerivAt g d u at hd
    by_cases hi : i.2=true
    · exact ⟨d,by simpa only [f,orientedStripDifference,if_pos hi] using hd,
        by simpa only [if_pos hi] using hbound⟩
    · have hh' : d ≤ -Real.pi/4 := by simpa only [if_neg hi] using hbound
      exact ⟨-d,by simpa only [f,orientedStripDifference,if_neg hi,Pi.neg_apply] using hd.neg,
        by linarith only [hh']⟩
  have hS : Convex ℝ S := by
    obtain ⟨l,r,_,_,_,_,hs,_,_⟩ := thirdHigherArcLift_geometry b α τ hb hτ hM hm hn
      hL (by omega : 80*(m+2) ≤ H+1) i hc.earlier
    change S=Ioo l r at hs
    rw [hs]
    exact convex_Ioo _ _
  exact hS.mul_sub_le_image_sub_of_le_deriv (f := f) (C := Real.pi/4)
    (fun u hu => (hd u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.deriv.symm ▸
      (hd u (interior_subset hu)).choose_spec.2)

private theorem fourthStrip_difference_bound_on_overlap (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) {u : ℝ} :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let J := thirdHigherCritical b p M m n
    FourthOverlapOrbitControl b p M m n q L H Q →
    stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) →
    stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2) →
    (u:UnitAddCircle)∈fourthHigherCritical b p M m n q →
    |firstStripGraphDifference α a id (fun _ => τ) x y q u| ≤ (b⁻¹)^(q/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := thirdHigherCritical b p M m n
  let f := firstForwardStripCurve α a id (fun _ => τ) x q u
  let g := firstBackwardStripCurve α a id (fun _ => τ) y q u
  intro hc hWF hWB hu
  have hu₂ : (u:UnitAddCircle)∈J := fourthHigherCritical_subset_third b p M m n q hu
  have hstrip := criticalStripCurves_in_strip b α τ a J (by omega : 0 < q) hu₂ hx hy
  obtain ⟨z,hz,he⟩ := interior_subset hu
  let w := baseReturn p z
  have hw : w∈criticalForwardStrip b p J q ∩ criticalBackwardStrip b p J q := by
    rw [criticalStrips_inter_eq_image_overlap b p J (by omega : 0 < q)]
    exact ⟨z,hz,rfl⟩
  have hphase : w.1=(u:UnitAddCircle)+(α:UnitAddCircle) := congrArg (· + (α:UnitAddCircle)) he
  have hfd := hWF _ hstrip.1 w hw.1 hphase.symm
  have hgd := hWB _ hstrip.2 w hw.2 hphase.symm
  obtain ⟨hf₀,hg₀⟩ := fourthStrip_curves_near_zero b α τ u hb hτ hM hm hn hq hx hy hc hu₂
  have hwBand := firstOverlap_pre_post_bands b hb₀ (by linarith) α τ M hM hc.earlier.earlier.initial z
    (hc.earlier.earlier.nested (hc.earlier.nested (hc.nested hz)))
  have hw₀ : dist w.2 0 < 1/4 :=
    (firstExpanding_dist_zero b hb₀ hwBand.2.2.2).trans_lt (firstStripAngleSize_lt_quarter hb)
  change |smallAngleLift f-smallAngleLift g| ≤ _
  rw [show smallAngleLift f-smallAngleLift g =
    (smallAngleLift f-smallAngleLift w.2)-(smallAngleLift g-smallAngleLift w.2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [smallAngleLift_dist_eq hf₀ hw₀,smallAngleLift_dist_eq hg₀ hw₀]
  exact (add_le_add hfd hgd).trans_eq (by ring)

/-- Exponential base-projection width, within each parent component,
of the actual fourth overlap. It does not assume fourth connectedness. -/
theorem fourthHigherCritical_exponential_base_width (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let J := thirdHigherCritical b p M m n
    FourthOverlapOrbitControl b p M m n q L H Q →
    stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) →
    stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2) →
    ∀ s∈fourthHigherCritical b p M m n q ∩ initialArc (initialBandRadius b) τ i,
    ∀ t∈fourthHigherCritical b p M m n q ∩ initialArc (initialBandRadius b) τ i,
      dist s t ≤ (8/Real.pi)*(b⁻¹)^(q/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := thirdHigherArcLift b p M m n i
  let a := p.2.1
  let x : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)
  let y : UnitAddCircle := 0
  let g := firstStripGraphDifference α a id (fun _ => τ) x y q
  have hx : x∈firstContracting b := interior_subset (firstContracting_half_interior b (by linarith))
  have hy : y∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb₀)
  intro hc hWF hWB s hs t ht
  obtain ⟨hs,hsi⟩ := hs
  obtain ⟨ht,hti⟩ := ht
  obtain ⟨u,hu,rfl⟩ := hsi
  obtain ⟨v,hv,rfl⟩ := hti
  have hu₂ := fourthHigherCritical_subset_third b p M m n q hs
  have hv₂ := fourthHigherCritical_subset_third b p M m n q ht
  have hu₁ := thirdHigherCritical_subset_second b p M m n hu₂
  have hv₁ := thirdHigherCritical_subset_second b p M m n hv₂
  have huS : u∈S := ⟨⟨⟨hu,secondHigherCritical_subset_first b p M m hu₁⟩,hu₁⟩,hu₂⟩
  have hvS : v∈S := ⟨⟨⟨hv,secondHigherCritical_subset_first b p M m hv₁⟩,hv₁⟩,hv₂⟩
  have hdiff := fourthStrip_difference_oriented_expand b α τ hb hτ hM hm hn hq hL hH hQ i hx hy hc
  have hb₁ : |g u| ≤ (b⁻¹)^(q/2) :=
    fourthStrip_difference_bound_on_overlap b α τ hb hτ hM hm hn hq hx hy hc hWF hWB hs
  have hb₂ : |g v| ≤ (b⁻¹)^(q/2) :=
    fourthStrip_difference_bound_on_overlap b α τ hb hτ hM hm hn hq hx hy hc hWF hWB ht
  have hd (z : ℝ) : |orientedStripDifference i z|=|z| := by
    unfold orientedStripDifference
    split
    · rfl
    · exact abs_neg _
  have hpair (u' v' : ℝ) (hu' : u'∈S) (hv' : v'∈S) (horder : u' ≤ v')
      (hb₁' : |g u'| ≤ (b⁻¹)^(q/2)) (hb₂' : |g v'| ≤ (b⁻¹)^(q/2)) :
      Real.pi/4*(v'-u') ≤ 2*(b⁻¹)^(q/2) := by
    have h := hdiff u' hu' v' hv' horder
    change Real.pi/4*(v'-u') ≤ orientedStripDifference i (g v')-orientedStripDifference i (g u') at h
    refine h.trans ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
    rw [hd,hd]
    exact (add_le_add hb₂' hb₁').trans_eq (by ring)
  have habs : Real.pi/4*|u-v| ≤ 2*(b⁻¹)^(q/2) := by
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hpair v u hvS huS h hb₂ hb₁
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hpair u v huS hvS h hb₁ hb₂
  refine (circle_dist_le_lift_dist u v).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
  linarith only [habs]

/-- Interior crossings, signed slope and exponential base width
hold on the same concrete fourth-time parameter cell. -/
theorem concrete_fourthHigher_base_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ m < n ∧ n < q ∧ IsOpen V ∧
        0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          ∀ i : InitialArcLabel,
            let S := fourthHigherCritical b p M m n q ∩ initialArc (initialBandRadius b) τ i
            S.Nonempty ∧ (∀ x∈S, ∀ y∈S, dist x y ≤ (8/Real.pi)*(b⁻¹)^(q/2)) ∧
            ∀ u∈thirdHigherArcLift b p M m n i,
              ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
                ∃ v, HasDerivAt (firstStripGraphDifference α p.2.1 id (fun _ => τ) x y q) v u ∧
                  (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  obtain ⟨B,hB,h⟩ := concrete_fourthStrips_width σ hσ M L K₁ K₂ K₃ hM hL hK₁ hK₂ hK₃
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,hn,hq,hH,hQ,hVo,hV,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,n,q,s,hm,hn,hq,hVo,hV,hsub,?_⟩
  intro τ hτ
  dsimp only
  intro i
  obtain ⟨hc,hWF,hWB⟩ := hgeo τ hτ
  have hwin : τ∈initialTwistWindow := Ioo_subset_Icc_self (hsub hτ)
  obtain ⟨u,hu,hui⟩ := fourthHigherCritical_meets_third_component b α τ hb' hwin hM hm hn hq
    hL (by omega) i hc
  exact ⟨⟨u,hu,hui.2⟩,
    fourthHigherCritical_exponential_base_width b α τ hb' hwin hM hm hn hq hL hH hQ i hc hWF hWB,
    fun u hu x hx y hy => fourthStrip_phase_transverse b α τ hb' hwin hM hm hn hq hL hH hQ i hx hy hc hu⟩

#print axioms fourthStrip_phase_transverse
#print axioms fourthStrip_difference_oriented_expand
#print axioms fourthHigherCritical_exponential_base_width
#print axioms concrete_fourthHigher_base_geometry

end
end AutonomousStrange.BaseProjective
