import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdStripDirectional

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- The third-strip phase derivative has the sign of the initial
sine slope at every point of the actual second higher component. -/
theorem thirdStrip_phase_transverse (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) {u : ℝ}
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    ThirdOverlapOrbitControl b p M m n L H →
    u∈secondHigherArcLift b p M m i →
    ∃ v, HasDerivAt (firstStripGraphDifference α a id (fun _ => τ) x y n) v u ∧
      (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc hu
  have hu' : (u:UnitAddCircle)∈secondHigherCritical b p M m := hu.2
  have ha : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨u,hu.1.1,rfl⟩
  have hC := firstHigherCritical_subset_initial b p M (secondHigherCritical_subset_first b p M m hu')
  obtain ⟨v,hv,he⟩ := thirdStrip_difference_directional b α hb hb₀
    (hasDerivAt_id u) (hasDerivAt_const u τ) hM hm hn hL hH hτ hx hy hc hu'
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

theorem thirdStrip_difference_oriented_expand (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := secondHigherArcLift b p M m i
    let g := firstStripGraphDifference α a id (fun _ => τ) x y n
    ThirdOverlapOrbitControl b p M m n L H →
      ∀ u∈S, ∀ v∈S, u ≤ v →
        Real.pi/4*(v-u) ≤ orientedStripDifference i (g v)-orientedStripDifference i (g u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := secondHigherArcLift b p M m i
  let g := firstStripGraphDifference α a id (fun _ => τ) x y n
  let f (u : ℝ) := orientedStripDifference i (g u)
  intro hc
  have hd (u : ℝ) (hu : u∈S) : ∃ d, HasDerivAt f d u ∧ Real.pi/4 ≤ d := by
    obtain ⟨d,hd,hbound⟩ := thirdStrip_phase_transverse b α τ hb hτ hM hm hn hL hH i hx hy hc hu
    change HasDerivAt g d u at hd
    by_cases hi : i.2=true
    · exact ⟨d,by simpa only [f,orientedStripDifference,if_pos hi] using hd,
        by simpa only [if_pos hi] using hbound⟩
    · have hh' : d ≤ -Real.pi/4 := by simpa only [if_neg hi] using hbound
      exact ⟨-d,by simpa only [f,orientedStripDifference,if_neg hi,Pi.neg_apply] using hd.neg,
        by linarith only [hh']⟩
  have hS : Convex ℝ S := by
    obtain ⟨l,r,_,_,_,_,hs,_,_⟩ := secondHigherArcLift_geometry b α τ hb hτ hM hm
      (by omega : 7*(M+2) ≤ L) i hc.earlier
    change S=Ioo l r at hs
    rw [hs]
    exact convex_Ioo _ _
  exact hS.mul_sub_le_image_sub_of_le_deriv (f := f) (C := Real.pi/4)
    (fun u hu => (hd u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.deriv.symm ▸
      (hd u (interior_subset hu)).choose_spec.2)

private theorem thirdStrip_difference_bound_on_overlap (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) {u : ℝ} :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let J := secondHigherCritical b p M m
    ThirdOverlapOrbitControl b p M m n L H →
    stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) →
    stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2) →
    (u:UnitAddCircle)∈thirdHigherCritical b p M m n →
    |firstStripGraphDifference α a id (fun _ => τ) x y n u| ≤ (b⁻¹)^(n/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := secondHigherCritical b p M m
  let f := firstForwardStripCurve α a id (fun _ => τ) x n u
  let g := firstBackwardStripCurve α a id (fun _ => τ) y n u
  intro hc hWF hWB hu
  have hu₂ : (u:UnitAddCircle)∈J := thirdHigherCritical_subset_second b p M m n hu
  have hstrip := criticalStripCurves_in_strip b α τ a J (by omega : 0 < n) hu₂ hx hy
  obtain ⟨z,hz,he⟩ := interior_subset hu
  let w := baseReturn p z
  have hw : w∈criticalForwardStrip b p J n ∩ criticalBackwardStrip b p J n := by
    rw [criticalStrips_inter_eq_image_overlap b p J (by omega : 0 < n)]
    exact ⟨z,hz,rfl⟩
  have hphase : w.1=(u:UnitAddCircle)+(α:UnitAddCircle) := congrArg (· + (α:UnitAddCircle)) he
  have hfd := hWF _ hstrip.1 w hw.1 hphase.symm
  have hgd := hWB _ hstrip.2 w hw.2 hphase.symm
  obtain ⟨hf₀,hg₀⟩ := thirdStrip_curves_near_zero b α τ u hb hτ hM hm hn hx hy hc hu₂
  have hwBand := firstOverlap_pre_post_bands b hb₀ (by linarith) α τ M hM hc.earlier.initial z
    (hc.earlier.nested (hc.nested hz))
  have hw₀ : dist w.2 0 < 1/4 :=
    (firstExpanding_dist_zero b hb₀ hwBand.2.2.2).trans_lt (firstStripAngleSize_lt_quarter hb)
  change |smallAngleLift f-smallAngleLift g| ≤ _
  rw [show smallAngleLift f-smallAngleLift g =
    (smallAngleLift f-smallAngleLift w.2)-(smallAngleLift g-smallAngleLift w.2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [smallAngleLift_dist_eq hf₀ hw₀,smallAngleLift_dist_eq hg₀ hw₀]
  exact (add_le_add hfd hgd).trans_eq (by ring)

/-- Exponential base-projection width, within each parent component,
of the actual third overlap. It does not assume third connectedness. -/
theorem thirdHigherCritical_exponential_base_width (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let J := secondHigherCritical b p M m
    ThirdOverlapOrbitControl b p M m n L H →
    stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) →
    stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2) →
    ∀ s∈thirdHigherCritical b p M m n ∩ initialArc (initialBandRadius b) τ i,
    ∀ t∈thirdHigherCritical b p M m n ∩ initialArc (initialBandRadius b) τ i,
      dist s t ≤ (8/Real.pi)*(b⁻¹)^(n/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := secondHigherArcLift b p M m i
  let a := p.2.1
  let x : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)
  let y : UnitAddCircle := 0
  let g := firstStripGraphDifference α a id (fun _ => τ) x y n
  have hx : x∈firstContracting b := interior_subset (firstContracting_half_interior b (by linarith))
  have hy : y∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb₀)
  intro hc hWF hWB s hs t ht
  obtain ⟨hs,hsi⟩ := hs
  obtain ⟨ht,hti⟩ := ht
  obtain ⟨u,hu,rfl⟩ := hsi
  obtain ⟨v,hv,rfl⟩ := hti
  have hu₂ := thirdHigherCritical_subset_second b p M m n hs
  have hv₂ := thirdHigherCritical_subset_second b p M m n ht
  have huS : u∈S := ⟨⟨hu,secondHigherCritical_subset_first b p M m hu₂⟩,hu₂⟩
  have hvS : v∈S := ⟨⟨hv,secondHigherCritical_subset_first b p M m hv₂⟩,hv₂⟩
  have hdiff := thirdStrip_difference_oriented_expand b α τ hb hτ hM hm hn hL hH i hx hy hc
  have hb₁ : |g u| ≤ (b⁻¹)^(n/2) :=
    thirdStrip_difference_bound_on_overlap b α τ hb hτ hM hm hn hx hy hc hWF hWB hs
  have hb₂ : |g v| ≤ (b⁻¹)^(n/2) :=
    thirdStrip_difference_bound_on_overlap b α τ hb hτ hM hm hn hx hy hc hWF hWB ht
  have hd (z : ℝ) : |orientedStripDifference i z|=|z| := by
    unfold orientedStripDifference
    split
    · rfl
    · exact abs_neg _
  have hpair (u' v' : ℝ) (hu' : u'∈S) (hv' : v'∈S) (horder : u' ≤ v')
      (hb₁' : |g u'| ≤ (b⁻¹)^(n/2)) (hb₂' : |g v'| ≤ (b⁻¹)^(n/2)) :
      Real.pi/4*(v'-u') ≤ 2*(b⁻¹)^(n/2) := by
    have h := hdiff u' hu' v' hv' horder
    change Real.pi/4*(v'-u') ≤ orientedStripDifference i (g v')-orientedStripDifference i (g u') at h
    refine h.trans ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
    rw [hd,hd]
    exact (add_le_add hb₂' hb₁').trans_eq (by ring)
  have habs : Real.pi/4*|u-v| ≤ 2*(b⁻¹)^(n/2) := by
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hpair v u hvS huS h hb₂ hb₁
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hpair u v huS hvS h hb₁ hb₂
  refine (circle_dist_le_lift_dist u v).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
  linarith only [habs]

/-- The third crossings, signed slope and exponential base diameter
hold on the same concrete open positive-measure parameter set. -/
theorem concrete_thirdHigher_base_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (V : Set ℝ), M < m ∧ m < n ∧ IsOpen V ∧
        0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          ∀ i : InitialArcLabel,
            let S := thirdHigherCritical b p M m n ∩ initialArc (initialBandRadius b) τ i
            S.Nonempty ∧ (∀ s∈S, ∀ t∈S, dist s t ≤ (8/Real.pi)*(b⁻¹)^(n/2)) ∧
            ∀ u∈secondHigherArcLift b p M m i,
              ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
                ∃ v, HasDerivAt (firstStripGraphDifference α p.2.1 id (fun _ => τ) x y n) v u ∧
                  (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  obtain ⟨B,hB,h⟩ := concrete_thirdStrips_width σ hσ M L K₁ K₂ hM hL hK₁ hK₂
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,V,hm,hn,hH,hVo,hV,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,n,V,hm,hn,hVo,hV,hsub,?_⟩
  intro τ hτ
  dsimp only
  intro i
  obtain ⟨hc,hWF,hWB⟩ := hgeo τ hτ
  have hwin : τ∈initialTwistWindow := Ioo_subset_Icc_self (hsub hτ)
  have hL' : 7*(M+2) ≤ L := by omega
  obtain ⟨u,hu,hui⟩ := thirdHigherCritical_meets_second_component b α τ hb' hwin hM hm hn hL' i hc
  exact ⟨⟨u,hu,hui.2⟩,
    thirdHigherCritical_exponential_base_width b α τ hb' hwin hM hm hn hL hH i hc hWF hWB,
    fun u hu x hx y hy => thirdStrip_phase_transverse b α τ hb' hwin hM hm hn hL hH i hx hy hc hu⟩

#print axioms thirdStrip_phase_transverse
#print axioms thirdStrip_difference_oriented_expand
#print axioms thirdHigherCritical_exponential_base_width
#print axioms concrete_thirdHigher_base_geometry

end
end AutonomousStrange.BaseProjective
