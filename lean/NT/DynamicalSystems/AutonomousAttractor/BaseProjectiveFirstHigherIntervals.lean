import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherExponentialWidth

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
noncomputable section

/-- The distinguished real lift of one initial critical arc. -/
def initialPhaseLift (b τ : ℝ) (i : InitialArcLabel) : Set ℝ :=
  Ioo (initialEndpoint (initialBandRadius b) τ i false)
    (initialEndpoint (initialBandRadius b) τ i true)

/-- Lift the actual projected overlap to its initial arc, before taking interiors. -/
def firstRawHigherArcLift (b : ℝ) (p : Parameter) (M : ℕ) (i : InitialArcLabel) : Set ℝ :=
  initialPhaseLift b p.2.2 i ∩
    ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' firstOverlap b p M)

/-- Lift the actual first higher region to the same initial arc. -/
def firstHigherArcLift (b : ℝ) (p : Parameter) (M : ℕ) (i : InitialArcLabel) : Set ℝ :=
  initialPhaseLift b p.2.2 i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' firstHigherCritical b p M

/-- For every phase in the initial region, a zero of a genuine pair
of lifted seed curves is equivalent to membership in the raw projection. -/
theorem firstOverlap_projection_iff_graph_zero (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    {u : ℝ} (hu : (u:UnitAddCircle)∈firstCritical b τ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    (u:UnitAddCircle)∈Prod.fst '' firstOverlap b p M ↔
      ∃ x∈firstContracting b, ∃ y∈firstExpanding b,
        firstStripGraphDifference α p.2.1 id (fun _ => τ) x y M u=0 := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  change (u:UnitAddCircle)∈Prod.fst '' firstOverlap b p M ↔ _
  have hlifts {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
      let f := firstForwardStripCurve α a id (fun _ => τ) x M u
      let g := firstBackwardStripCurve α a id (fun _ => τ) y M u
      ((smallAngleLift f:UnitAddCircle)=f ∧ (smallAngleLift g:UnitAddCircle)=g) := by
    exact ⟨(smallAngleLift_exact
      (firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx hM hτ hu hNR)
      le_rfl).1,
      (smallAngleLift_exact
        (firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy M hu hNR)
        le_rfl).1⟩
  constructor
  · rintro ⟨z,hz,hzu⟩
    let w := baseReturn p z
    have hw : w∈firstForwardStrip b p M ∩ firstBackwardStrip b p M := by
      rw [firstStrips_inter_eq_image_overlap b p hM]
      exact ⟨z,hz,rfl⟩
    have hp : ((u:UnitAddCircle)+(α:UnitAddCircle),w.2)=w :=
      Prod.ext (congrArg (· + (α:UnitAddCircle)) hzu.symm) rfl
    obtain ⟨_,x,hx,hf⟩ := (firstForwardStrip_slice b p hM (u:UnitAddCircle) w.2).mp (hp ▸ hw.1)
    obtain ⟨_,y,hy,hg⟩ := (firstBackwardStrip_slice b p M (u:UnitAddCircle) w.2).mp (hp ▸ hw.2)
    refine ⟨x,hx,y,hy,sub_eq_zero.mpr ?_⟩
    change smallAngleLift (firstForwardStripCurve α a id (fun _ => τ) x M u) =
      smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) y M u)
    unfold firstForwardStripCurve firstBackwardStripCurve forwardCurveFiber backwardCurveFiber
    rw [forwardSeed_coe α a id (fun _ => τ) M u,backwardSeed_coe α a id (fun _ => τ) M u]
    change smallAngleLift _ = smallAngleLift _
    exact congrArg smallAngleLift (hf.trans hg.symm)
  · rintro ⟨x,hx,y,hy,hxy⟩
    let f := firstForwardStripCurve α a id (fun _ => τ) x M u
    let g := firstBackwardStripCurve α a id (fun _ => τ) y M u
    have hl : smallAngleLift f=smallAngleLift g := sub_eq_zero.mp hxy
    have he : f=g := (hlifts hx hy).1.symm.trans
      ((congrArg ((↑) : ℝ→UnitAddCircle) hl).trans (hlifts hx hy).2)
    let w : Torus := ((u:UnitAddCircle)+(α:UnitAddCircle),f)
    have hw : w∈firstForwardStrip b p M ∩ firstBackwardStrip b p M := by
      constructor
      · exact firstForwardStripCurve_mem b α a id (fun _ => τ) hx hM hu
      · change ((u:UnitAddCircle)+(α:UnitAddCircle),f)∈firstBackwardStrip b p M
        rw [he]
        exact firstBackwardStripCurve_mem b α a id (fun _ => τ) hy M hu
    rw [firstStrips_inter_eq_image_overlap b p hM] at hw
    obtain ⟨z,hz,hwz⟩ := hw
    exact ⟨z,hz,add_right_cancel (congrArg Prod.fst hwz)⟩

/-- At fixed phase and twist, the exact real strip difference is
continuous in the pair of seed fibers. -/
theorem orientedStripDifference_continuous_seeds (α τ : ℝ) (a : Pos)
    (M : ℕ) (i : InitialArcLabel) (u : ℝ) :
    Continuous (fun xy : UnitAddCircle × UnitAddCircle =>
      orientedStripDifference i (firstStripGraphDifference α a id (fun _ => τ) xy.1 xy.2 M u)) := by
  let p : Parameter := (α,a,τ)
  have hF : Continuous (fun xy : UnitAddCircle × UnitAddCircle =>
      smallAngleLift (firstForwardStripCurve α a id (fun _ => τ) xy.1 M u)) :=
    smallAngleLift_continuous.comp
      (continuous_snd.comp (((baseReturn p).continuous.iterate M).comp
        (continuous_const.prodMk continuous_fst)))
  have hB : Continuous (fun xy : UnitAddCircle × UnitAddCircle =>
      smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) xy.2 M u)) :=
    smallAngleLift_continuous.comp
      (continuous_snd.comp (((baseReturn p).symm.continuous.iterate M).comp
        (continuous_const.prodMk continuous_snd)))
  by_cases hi : i.2=true
  · simpa only [orientedStripDifference,if_pos hi,firstStripGraphDifference] using hF.sub hB
  · simpa only [orientedStripDifference,if_neg hi,firstStripGraphDifference] using (hF.sub hB).neg

/-- The raw projection inside any initial arc is order-connected. For
intermediate phases, two seed pairs found at the outer phases give
opposite signs. The product of the seed arcs is preconnected. -/
theorem firstRawHigherArcLift_ordConnected (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    (firstRawHigherArcLift b (α,scaleAnisotropy b (by linarith),τ) M i).OrdConnected := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := initialPhaseLift b τ i
  have hcrit (u : ℝ) (hu : u∈J) : (u:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩
  have hzero (q : ℝ) :
      orientedStripDifference i q=0 ↔ q=0 := by
    by_cases hi : i.2=true <;> simp [orientedStripDifference,hi]
  refine ⟨?_⟩
  intro s hs t ht u hu
  change s∈J ∧ (s:UnitAddCircle)∈Prod.fst '' firstOverlap b p M at hs
  change t∈J ∧ (t:UnitAddCircle)∈Prod.fst '' firstOverlap b p M at ht
  have huJ : u∈J := ⟨hs.1.1.trans_le hu.1,hu.2.trans_lt ht.1.2⟩
  have hs' := (firstOverlap_projection_iff_graph_zero b α τ hb hτ hM hNR (hcrit s hs.1)).mp hs.2
  have ht' := (firstOverlap_projection_iff_graph_zero b α τ hb hτ hM hNR (hcrit t ht.1)).mp ht.2
  obtain ⟨x,hx,y,hy,hxy⟩ := hs'
  obtain ⟨v,hv,w,hw,hvw⟩ := ht'
  let g (xy : UnitAddCircle × UnitAddCircle) (r : ℝ) :=
    orientedStripDifference i (firstStripGraphDifference α a id (fun _ => τ) xy.1 xy.2 M r)
  have hxys : g (x,y) s=0 := (hzero _).mpr hxy
  have hvwt : g (v,w) t=0 := (hzero _).mpr hvw
  have hxu : 0 ≤ g (x,y) u := by
    have h := firstStripGraphDifference_oriented_expand b α τ hb hτ hM hNR i hx hy s hs.1 u huJ hu.1
    change Real.pi/4 * (u-s) ≤ g (x,y) u-g (x,y) s at h
    rw [hxys,sub_zero] at h
    exact (mul_nonneg (by positivity) (sub_nonneg.mpr hu.1)).trans h
  have hvu : g (v,w) u ≤ 0 := by
    have h := firstStripGraphDifference_oriented_expand b α τ hb hτ hM hNR i hv hw u huJ t ht.1 hu.2
    change Real.pi/4 * (t-u) ≤ g (v,w) t-g (v,w) u at h
    rw [hvwt,zero_sub] at h
    exact neg_nonneg.mp ((mul_nonneg (by positivity) (sub_nonneg.mpr hu.2)).trans h)
  have harcs := firstScale_arc_realization b (by linarith)
  have hC : IsPreconnected (firstContracting b) := by
    rw [harcs.2]
    exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
  have hE : IsPreconnected (firstExpanding b) := by
    rw [harcs.1]
    exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
  have hIV := (hC.prod hE).intermediate_value
    (a := (v,w)) (b := (x,y)) ⟨hv,hw⟩ ⟨hx,hy⟩
    (orientedStripDifference_continuous_seeds α τ a M i u).continuousOn
  obtain ⟨⟨c,d⟩,hcd,hz⟩ := hIV (show (0:ℝ)∈Icc (g (v,w) u) (g (x,y) u) from ⟨hvu,hxu⟩)
  exact ⟨huJ,(firstOverlap_projection_iff_graph_zero b α τ hb hτ hM hNR (hcrit u huJ)).mpr
    ⟨c,hcd.1,d,hcd.2,(hzero _).mp hz⟩⟩

theorem firstHigherArcLift_eq_interior (b : ℝ) (p : Parameter) (M : ℕ) (i : InitialArcLabel) :
    firstHigherArcLift b p M i=interior (firstRawHigherArcLift b p M i) := by
  have hq : IsOpenMap ((↑) : ℝ→UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have hi : IsOpen (initialPhaseLift b p.2.2 i) := isOpen_Ioo
  unfold firstHigherArcLift firstRawHigherArcLift firstHigherCritical
  rw [hq.preimage_interior_eq_interior_preimage (AddCircle.continuous_mk' 1),
    interior_inter,hi.interior_eq]

/-- A bounded nonempty open order-connected subset of the real line
is the open interval between its infimum and supremum. -/
private theorem open_ordConnected_eq_Ioo {S : Set ℝ} (hS : IsOpen S) (hC : S.OrdConnected)
    (hne : S.Nonempty) (hlo : BddBelow S) (hhi : BddAbove S) : S=Ioo (sInf S) (sSup S) := by
  apply subset_antisymm
  · have h : S ⊆ Icc (sInf S) (sSup S) := fun _ hx => ⟨csInf_le hlo hx,le_csSup hhi hx⟩
    rw [← interior_Icc]
    exact interior_maximal h hS
  · intro u hu
    obtain ⟨x,hx,hxu⟩ := exists_lt_of_csInf_lt hne hu.1
    obtain ⟨y,hy,huy⟩ := exists_lt_of_lt_csSup hne hu.2
    exact hC.out hx hy ⟨hxu.le,huy.le⟩

/-- There is exactly one nonempty open lifted interval of the actual
first higher critical region within each initial arc. -/
theorem firstHigherArcLift_eq_Ioo (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := firstHigherArcLift b p M i
    S=Ioo (sInf S) (sSup S) ∧ sInf S<sSup S := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := firstHigherArcLift b p M i
  change S=Ioo (sInf S) (sSup S) ∧ _
  have hI : S=interior (firstRawHigherArcLift b p M i) := firstHigherArcLift_eq_interior b p M i
  have ho : IsOpen S := hI ▸ isOpen_interior
  have hoC : S.OrdConnected := hI ▸ (firstRawHigherArcLift_ordConnected b α τ hb hτ hM hNR i).interior
  obtain ⟨θ,hθ,hθi⟩ := firstHigherCritical_meets_initialArc b α τ hb hτ M hNR i
  obtain ⟨u,hu,rfl⟩ := hθi
  have huS : u∈S := ⟨hu,hθ⟩
  have he := open_ordConnected_eq_Ioo ho hoC ⟨u,huS⟩
    ⟨initialEndpoint (initialBandRadius b) τ i false,fun _ x => x.1.1.le⟩
    ⟨initialEndpoint (initialBandRadius b) τ i true,fun _ x => x.1.2.le⟩
  refine ⟨he,?_⟩
  have hu' : u∈Ioo (sInf S) (sSup S) := he ▸ huS
  exact hu'.1.trans hu'.2

theorem firstHigherCritical_initialArc_eq_image_Ioo (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ∃ l r : ℝ, l<r ∧ firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i =
      ((↑) : ℝ→UnitAddCircle) '' Ioo l r := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := firstHigherArcLift b p M i
  obtain ⟨he,hlr⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hNR i
  change S=Ioo (sInf S) (sSup S) at he
  refine ⟨sInf S,sSup S,hlr,?_⟩
  rw [← he]
  ext θ
  constructor
  · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
    exact ⟨u,⟨hu,hθ⟩,rfl⟩
  · rintro ⟨u,⟨hu,hθ⟩,rfl⟩
    exact ⟨hθ,u,hu,rfl⟩

/-- Intersecting with one initial arc gives the connected component
of the new region at any point of that intersection. -/
theorem firstHigherCritical_connectedComponentIn (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel)
    {θ : UnitAddCircle}
    (hθ : θ∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (hi : θ∈initialArc (initialBandRadius b) τ i) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    connectedComponentIn (firstHigherCritical b p M) θ =
      firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := firstHigherCritical b p M
  let U := initialArc (initialBandRadius b) τ i
  change connectedComponentIn S θ=S∩U
  have hs : S ⊆ firstCritical b τ := firstHigherCritical_subset_initial b p M
  have hu : connectedComponentIn S θ ⊆ U := by
    have ht := connectedComponentIn_mono θ hs
    rw [initialArc_connectedComponentIn hb hτ i hi] at ht
    exact ht
  obtain ⟨l,r,hlr,he⟩ := firstHigherCritical_initialArc_eq_image_Ioo b α τ hb hτ hM hNR i
  have hc : IsPreconnected (S∩U) := by
    change IsPreconnected (firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i)
    rw [he]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  exact (subset_inter (connectedComponentIn_subset _ _) hu).antisymm
    (hc.subset_connectedComponentIn ⟨hθ,hi⟩ inter_subset_left)

/-- Each eligible frequency has an open positive-measure twist set
on which the exact new region has four nonempty interval components,
one per initial arc, with the proved exponential width in each. -/
theorem firstHigher_positive_measure_interval_geometry (σ : ℝ) (hσ : 0 < σ) (M : ℕ) (hM : 0 < M) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (U : Set ℝ), IsOpen U ∧ 0 < volume U ∧ U ⊆ Ioo (1/8) (3/8) ∧
        ∀ τ∈U, ∀ i : InitialArcLabel,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let S := firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i
          (∃ l r : ℝ, l<r ∧ S=((↑) : ℝ→UnitAddCircle) '' Ioo l r) ∧
          (∀ x∈S, connectedComponentIn (firstHigherCritical b p M) x=S) ∧
          ∀ x∈S, ∀ y∈S, dist x y ≤ (4/Real.pi)*(((b⁻¹)^2)^M + ((2/b)^2)^M) := by
  obtain ⟨B,hB,h⟩ := positive_measure_initialNoShortReturn σ hσ M hM
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨U,ho,hv,hs,hret⟩ := h b hb (α:UnitAddCircle) hα
  have hb₂₄ := hB.trans hb
  refine ⟨hb₂₄,U,ho,hv,hs,?_⟩
  intro τ hτ i
  have ht : τ∈initialTwistWindow := Ioo_subset_Icc_self (hs hτ)
  exact ⟨firstHigherCritical_initialArc_eq_image_Ioo b α τ hb₂₄ ht hM (hret τ hτ) i,
    fun _ hx => firstHigherCritical_connectedComponentIn b α τ hb₂₄ ht hM (hret τ hτ) i hx.1 hx.2,
    fun _ hx _ hy => firstHigherCritical_exponential_base_width b α τ hb₂₄ ht hM (hret τ hτ) i
      hx.1 hy.1 hx.2 hy.2⟩

#print axioms firstOverlap_projection_iff_graph_zero
#print axioms orientedStripDifference_continuous_seeds
#print axioms firstRawHigherArcLift_ordConnected
#print axioms firstHigherArcLift_eq_interior
#print axioms firstHigherArcLift_eq_Ioo
#print axioms firstHigherCritical_initialArc_eq_image_Ioo
#print axioms firstHigherCritical_connectedComponentIn
#print axioms firstHigher_positive_measure_interval_geometry

end
end AutonomousStrange.BaseProjective
