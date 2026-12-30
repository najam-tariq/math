import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripTransverse

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- On the quarter-circle chart, differences of the real lifts realize
the actual circle distance. -/
theorem smallAngleLift_dist_eq {x y : UnitAddCircle}
    (hx : dist x 0 < 1/4) (hy : dist y 0 < 1/4) :
    |smallAngleLift x-smallAngleLift y| = dist x y := by
  obtain ⟨hx',hxd⟩ := smallAngleLift_exact hx le_rfl
  obtain ⟨hy',hyd⟩ := smallAngleLift_exact hy le_rfl
  have h : |smallAngleLift x-smallAngleLift y| ≤ |(1:ℝ)|/2 := by
    have hd := (abs_sub (smallAngleLift x) (smallAngleLift y)).trans (add_le_add hxd hyd)
    rw [abs_one]
    linarith only [hd,hx,hy]
  calc
    _ = ‖((smallAngleLift x-smallAngleLift y:ℝ):UnitAddCircle)‖ :=
      ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr h).symm
    _ = dist x y := by rw [AddCircle.coe_sub,hx',hy',dist_eq_norm]

/-- Orient a scalar strip difference so it increases on the given initial arc. -/
def orientedStripDifference (i : InitialArcLabel) (g : ℝ) : ℝ :=
  if i.2=true then g else -g

/-- The signed slope estimate integrated on the real lift of an initial arc. -/
theorem firstStripGraphDifference_oriented_expand (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let J := Ioo (initialEndpoint (initialBandRadius b) τ i false)
      (initialEndpoint (initialBandRadius b) τ i true)
    let g := firstStripGraphDifference α (scaleAnisotropy b (by linarith)) id (fun _ => τ) x y M
    ∀ u∈J, ∀ v∈J, u≤v →
      Real.pi/4 * (v-u) ≤ orientedStripDifference i (g v)-orientedStripDifference i (g u) := by
  dsimp only
  let J := Ioo (initialEndpoint (initialBandRadius b) τ i false)
    (initialEndpoint (initialBandRadius b) τ i true)
  let g := firstStripGraphDifference α (scaleAnisotropy b (by linarith)) id (fun _ => τ) x y M
  let f : ℝ→ℝ := fun u => orientedStripDifference i (g u)
  have hd (u : ℝ) (hu : u∈J) : ∃ d, HasDerivAt f d u ∧ Real.pi/4 ≤ d := by
    have harc : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨u,hu,rfl⟩
    obtain ⟨d,hd,hbound⟩ := firstStripGraphDifference_phase_transverse b α τ hb hτ hNR hM i harc hx hy
    change HasDerivAt g d u at hd
    by_cases hi : i.2=true
    · exact ⟨d,by simpa only [f,orientedStripDifference,if_pos hi] using hd,
        by simpa only [if_pos hi] using hbound⟩
    · have hneg : d ≤ -Real.pi/4 := by simpa only [if_neg hi] using hbound
      exact ⟨-d,by simpa only [f,orientedStripDifference,if_neg hi,Pi.neg_apply] using hd.neg,
        by linarith only [hneg]⟩
  exact (convex_Ioo (𝕜 := ℝ) _ _ :
      Convex ℝ J).mul_sub_le_image_sub_of_le_deriv
    (f := f) (C := Real.pi/4)
    (fun u hu => (hd u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.1.deriv.symm ▸
      (hd u (interior_subset hu)).choose_spec.2)

/-- The unsigned version of the integrated slope estimate. -/
theorem firstStripGraphDifference_expand (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let J := Ioo (initialEndpoint (initialBandRadius b) τ i false)
      (initialEndpoint (initialBandRadius b) τ i true)
    let g := firstStripGraphDifference α (scaleAnisotropy b (by linarith)) id (fun _ => τ) x y M
    ∀ u∈J, ∀ v∈J, Real.pi/4 * |v-u| ≤ |g v-g u| := by
  dsimp only
  let J := Ioo (initialEndpoint (initialBandRadius b) τ i false)
    (initialEndpoint (initialBandRadius b) τ i true)
  let g := firstStripGraphDifference α (scaleAnisotropy b (by linarith)) id (fun _ => τ) x y M
  have hmono := firstStripGraphDifference_oriented_expand b α τ hb hτ hM hNR i hx hy
  have hordered (u : ℝ) (hu : u∈J) (v : ℝ) (hv : v∈J) (huv : u≤v) :
      Real.pi/4 * |v-u| ≤ |g v-g u| := by
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    refine (hmono u hu v hv huv).trans ?_
    by_cases hi : i.2=true
    · simpa only [orientedStripDifference,if_pos hi] using le_abs_self (g v-g u)
    · simpa only [orientedStripDifference,if_neg hi,neg_sub_neg,abs_sub_comm (g u) (g v)]
        using le_abs_self (g u-g v)
  intro u hu v hv
  change Real.pi/4 * |v-u| ≤ |g v-g u|
  rcases le_total u v with huv | hvu
  · exact hordered u hu v hv huv
  · simpa only [abs_sub_comm u v,abs_sub_comm (g u) (g v)] using hordered v hv u hu hvu

/-- At an actual base overlap, any two seed graphs differ in angle
by at most the sum of the two fiber widths. -/
theorem firstStripGraphDifference_bound_on_overlap (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {u : ℝ} (hu : (u:UnitAddCircle)∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (hcrit : (u:UnitAddCircle)∈firstCritical b τ) :
    |firstStripGraphDifference α (scaleAnisotropy b (by linarith)) id (fun _ => τ) x y M u| ≤
      ((b⁻¹)^2)^M/2 + ((2/b)^2)^M/2 := by
  have hb₀ : 0 < b := by linarith
  have h₄ : 4 ≤ b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  obtain ⟨z,hz,hzp⟩ := interior_subset hu
  let w := baseReturn p z
  have hw : w∈firstForwardStrip b p M ∩ firstBackwardStrip b p M := by
    rw [firstStrips_inter_eq_image_overlap b p hM]
    exact ⟨z,hz,rfl⟩
  have hphase : w.1=(u:UnitAddCircle)+(α:UnitAddCircle) :=
    congrArg (· + (α:UnitAddCircle)) hzp
  let f := firstForwardStripCurve α a id (fun _ => τ) x M u
  let g := firstBackwardStripCurve α a id (fun _ => τ) y M u
  have hf := firstForwardStripCurve_mem b α a id (fun _ => τ) hx hM hcrit
  have hg := firstBackwardStripCurve_mem b α a id (fun _ => τ) hy M hcrit
  have hfd := firstForwardStrip_fiber_width b hb₀ h₄ α τ M hM hNR _ hf w hw.1 hphase.symm
  have hgd := firstBackwardStrip_fiber_width b hb₀ h₄ α τ M hNR _ hg w hw.2 hphase.symm
  have hf₀ : dist f 0 < 1/4 :=
    firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx hM hτ hcrit hNR
  have hg₀ : dist g 0 < 1/4 :=
    firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy M hcrit hNR
  have hbnd := firstOverlap_pre_post_bands b hb₀ h₄ α τ M hM hNR z hz
  have hw₀ : dist w.2 0 < 1/4 :=
    (firstExpanding_dist_zero b hb₀ hbnd.2.2.2).trans_lt (firstStripAngleSize_lt_quarter hb)
  change |smallAngleLift f-smallAngleLift g| ≤ _
  rw [show smallAngleLift f-smallAngleLift g =
    (smallAngleLift f-smallAngleLift w.2)-(smallAngleLift g-smallAngleLift w.2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [smallAngleLift_dist_eq hf₀ hw₀,smallAngleLift_dist_eq hg₀ hw₀]
  exact add_le_add hfd hgd

/-- The actual first projected overlap has an exponential width on
each initial arc. No connectedness assumption is needed. -/
theorem firstHigherCritical_exponential_base_width (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel)
    {s t : UnitAddCircle}
    (hs : s∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (ht : t∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (hsi : s∈initialArc (initialBandRadius b) τ i)
    (hti : t∈initialArc (initialBandRadius b) τ i) :
    dist s t ≤ (4/Real.pi)*(((b⁻¹)^2)^M + ((2/b)^2)^M) := by
  have hcrit (z : UnitAddCircle) (hz : z∈initialArc (initialBandRadius b) τ i) :
      z∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,hz⟩
  have hsc := hcrit s hsi
  have htc := hcrit t hti
  obtain ⟨u,hu,rfl⟩ := hsi
  obtain ⟨v,hv,rfl⟩ := hti
  have hx : ((1/2:ℝ):UnitAddCircle)∈firstContracting b :=
    interior_subset (firstContracting_half_interior b (by linarith))
  have hy : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b (by linarith))
  have hl := firstStripGraphDifference_expand b α τ hb hτ hM hNR i hx hy u hu v hv
  have h₁ := firstStripGraphDifference_bound_on_overlap b α τ hb hτ hM hNR hx hy hs hsc
  have h₂ := firstStripGraphDifference_bound_on_overlap b α τ hb hτ hM hNR hx hy ht htc
  have hd := (abs_sub _ _).trans (add_le_add h₂ h₁)
  have he := hl.trans hd
  have hdist := circle_dist_le_lift_dist u v
  rw [abs_sub_comm u v] at hdist
  refine hdist.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
  linarith only [he]

#print axioms firstStripGraphDifference_oriented_expand
#print axioms firstStripGraphDifference_expand
#print axioms firstStripGraphDifference_bound_on_overlap
#print axioms firstHigherCritical_exponential_base_width

end
end AutonomousStrange.BaseProjective
