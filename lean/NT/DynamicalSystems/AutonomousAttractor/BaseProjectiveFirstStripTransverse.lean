import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripGraphDeriv

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

theorem firstForwardStripCurve_dist_zero_lt (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) (r τ : ℝ→ℝ) {x : UnitAddCircle} (hx : x∈firstContracting b) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : τ t∈initialTwistWindow) (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    dist (firstForwardStripCurve α (scaleAnisotropy b hb₀) r τ x M t) 0 < 1/4 := by
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let θ : UnitAddCircle := r t
  let z := ((baseReturn p)^[M-1]) (backPhaseOrbit p θ (M-1),x)
  have hz : z.1=θ := by
    dsimp only [z]
    rw [baseReturn_first_iterate]
    simp [backPhaseOrbit]
  have ha := forward_leg_avoids b α a r τ hx hcrit hNR
  have hav (k : ℕ) (hk : k < M-1) :
      phaseOrbit p (backPhaseOrbit p θ (M-1)) k∉firstCritical b (τ t) := by
    change phaseOrbit (α,a,τ t) (backPhaseOrbit (α,a,τ t) (r t:UnitAddCircle) (M-1)) k∉_
    rw [← forwardSeed_coe α a r τ M t]
    exact ha k hk
  have hC : z.2∈firstContracting b :=
    (firstStrip_forward_orbit b hb₀ (by linarith only [hb]) α (τ t) (backPhaseOrbit p θ (M-1))
      (M-1) hav hx hx).1
  have hF : firstForwardStripCurve α a r τ x M t=fiberForward p θ z.2 := by
    unfold firstForwardStripCurve forwardCurveFiber
    rw [forwardSeed_coe]
    have hpow : ((baseReturn p : Torus→Torus)^[M]) =
        ((baseReturn p : Torus→Torus) ∘ (baseReturn p)^[M-1]) := by
      funext u
      conv_lhs => rw [show M=M-1+1 by omega,iterate_succ_apply']
      rfl
    change (((baseReturn p)^[M]) (backPhaseOrbit p θ (M-1),x)).2=_
    rw [hpow]
    change fiberForward p z.1 z.2=_
    rw [hz]
  have hθ : θ∈firstCritical b (τ t) := hcrit
  rw [firstCritical_four_arcs b (τ t) hb ht] at hθ
  obtain ⟨i,hi⟩ := mem_iUnion.mp hθ
  have hδ := initialBandRadius_pos_le hb
  let s := BaseSine.sine θ-initialLevel i.1 (τ t)
  have hh := initialArc_sine_mem hδ.1.le hδ.2 ht i hi
  have hs : |s| < initialBandRadius b := abs_lt.mpr
    ⟨by dsimp [s]; linarith [hh.1],by dsimp [s]; linarith [hh.2]⟩
  let q := smallAngleLift (stretch p.2.1 z.2-((1/2:ℝ):UnitAddCircle))
  have hq : (q:UnitAddCircle)=stretch p.2.1 z.2-((1/2:ℝ):UnitAddCircle) ∧ |q| ≤ firstStripAngleSize b := by
    apply smallAngleLift_exact (firstStripAngleSize_lt_quarter hb)
    rw [dist_zero_right,← dist_eq_norm]
    exact firstContracting_stretch_dist_half b hb₀ hC
  rw [hF,fiberForward_sine_offset p i θ z.2 s q
    (by dsimp [p,s]; ring) (eq_add_of_sub_eq hq.1.symm)]
  have hdist : dist ((s+q:ℝ):UnitAddCircle) 0 ≤ |s+q| := by
    simpa only [AddCircle.coe_zero,sub_zero] using circle_dist_le_lift_dist (s+q) 0
  have hsum : |s|+|q| < (1/4:ℝ) := by
    linarith only [hs,hq.2,hδ.2,firstStripAngleSize_lt_band_half hb]
  exact hdist.trans_lt ((abs_add_le _ _).trans_lt hsum)

theorem firstBackwardStripCurve_dist_zero_lt (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) (r τ : ℝ→ℝ) {x : UnitAddCircle} (hx : x∈firstExpanding b) (M : ℕ)
    {t : ℝ} (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    dist (firstBackwardStripCurve α (scaleAnisotropy b hb₀) r τ x M t) 0 < 1/4 := by
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let θ : UnitAddCircle := r t
  have ha := backward_leg_avoids b α a r τ hx hcrit hNR
  have hav (k : ℕ) (hk : k < M) :
      backPhaseOrbit p (phaseOrbit p θ (M+1)) (k+1)∉firstCritical b (τ t) := by
    change backPhaseOrbit (α,a,τ t) (phaseOrbit (α,a,τ t) (r t:UnitAddCircle) (M+1)) (k+1)∉_
    rw [← backwardSeed_coe α a r τ M t]
    exact ha k hk
  have hE := (firstStrip_backward_orbit b hb₀ (by linarith only [hb]) α (τ t)
    (phaseOrbit p θ (M+1)) M hav hx hx).1
  unfold firstBackwardStripCurve backwardCurveFiber
  rw [backwardSeed_coe]
  exact (firstExpanding_dist_zero b hb₀ hE).trans_lt (firstStripAngleSize_lt_quarter hb)

def firstStripGraphDifference (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x y : UnitAddCircle)
    (M : ℕ) (s : ℝ) : ℝ :=
  smallAngleLift (firstForwardStripCurve α a r τ x M s)-
    smallAngleLift (firstBackwardStripCurve α a r τ y M s)

/-- The estimate on the directional derivative holds in the real
angle charts used for the strip overlap, not just modulo a period. -/
theorem firstStripGraphDifference_directional (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {M : ℕ} (hM : 0 < M) (ht : τ t∈initialTwistWindow)
    (hcrit : (r t:UnitAddCircle)∈firstCritical b (τ t))
    (hNR : initialNoShortReturn b (τ t) (α:UnitAddCircle) M) :
    ∃ v, HasDerivAt (firstStripGraphDifference α (scaleAnisotropy b hb₀) r τ x y M) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 10*(b⁻¹)^2*stripKickBound dr dτ := by
  obtain ⟨a,ha,ha'⟩ := firstForwardStripCurve_directional b hb hb₀ α hr hτ hx hM hcrit hNR
  obtain ⟨c,hc,hc'⟩ := firstBackwardStripCurve_directional b hb hb₀ α hr hτ hy M hcrit hNR
  have haReal := ha.smallAngleLift (firstForwardStripCurve_dist_zero_lt b hb hb₀ α r τ hx hM ht hcrit hNR)
  have hcReal := hc.smallAngleLift (firstBackwardStripCurve_dist_zero_lt b hb hb₀ α r τ hy M hcrit hNR)
  refine ⟨a-c,haReal.sub hcReal,?_⟩
  let f := BaseSine.slope (r t:UnitAddCircle)*dr+dτ
  change |a-c-f| ≤ _
  rw [show a-c-f=(a-f)-c by ring]
  exact ((abs_sub _ _).trans (add_le_add ha' hc')).trans_eq (by ring)

/-- Every pair of strip curves has the same transverse slope sign
on an initial arc: positive on its rising branch and negative on
its falling branch, with magnitude at least π/4. -/
theorem firstStripGraphDifference_phase_transverse (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    (hM : 0 < M) (i : InitialArcLabel) {t : ℝ}
    (ht : (t:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    ∃ v, HasDerivAt (firstStripGraphDifference α (scaleAnisotropy b (by linarith)) id
        (fun _ => τ) x y M) v t ∧
      (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) := by
  have hb₀ : 0 < b := by linarith
  have hcrit : (t:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,ht⟩
  obtain ⟨v,hv,he⟩ := firstStripGraphDifference_directional b hb hb₀ α
    (hasDerivAt_id t) (hasDerivAt_const t τ) hx hy hM hτ hcrit hNR
  simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at he
  have hInv : b⁻¹ ≤ (1/24:ℝ) := by rw [←one_div]; exact (div_le_iff₀ hb₀).mpr (by nlinarith)
  have he' : |v-BaseSine.slope (t:UnitAddCircle)| ≤ Real.pi/4 := by
    refine he.trans ?_
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hInv 2) (show 0 ≤ 2*Real.pi by positivity)
    nlinarith only [h,Real.pi_pos]
  have he'' := abs_le.mp he'
  have hd := initialBandRadius_pos_le hb
  have hc := initialArc_signed_cosine hd.1.le hd.2 hτ i ht
  have hS := firstCritical_explicit_phase_slope b τ hb hτ hcrit
  refine ⟨v,hv,?_⟩
  by_cases hi : i.2=true
  · rw [if_pos hi] at hc
    rw [if_pos hi]
    have hp : 0 ≤ BaseSine.slope (t:UnitAddCircle) := by rw [BaseSine.slope,hc]; positivity
    rw [abs_of_nonneg hp] at hS
    linarith only [hS,he''.1]
  · rw [if_neg hi] at hc
    rw [if_neg hi]
    have hp : BaseSine.slope (t:UnitAddCircle) ≤ 0 := by
      rw [BaseSine.slope,hc]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (Real.sqrt_nonneg _))
    rw [abs_of_nonpos hp] at hS
    linarith only [hS,he''.2]

#print axioms firstStripGraphDifference_directional
#print axioms firstStripGraphDifference_phase_transverse

end
end AutonomousStrange.BaseProjective
