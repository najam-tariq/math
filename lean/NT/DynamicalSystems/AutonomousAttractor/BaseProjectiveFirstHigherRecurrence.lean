import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherVelocity

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- The verified diameter of an overlap component at return time M. -/
def firstHigherWidth (b : ℝ) (M : ℕ) : ℝ :=
  (4/Real.pi)*(((b⁻¹)^2)^M+((2/b)^2)^M)

/-- The Diophantine lower bound already excludes same-component
returns at the higher scale whenever it exceeds width plus margin. -/
theorem firstHigherCritical_no_same_return {b α τ σ ε : ℝ} (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    (hω : (α:UnitAddCircle)∈BaseDiophantine.good σ) {n : ℤ} (hn : n≠0)
    (hgap : ε+firstHigherWidth b M ≤ σ/(n:ℝ)^2) (i : InitialArcLabel)
    {x y : UnitAddCircle}
    (hx : x∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M ∩
      initialArc (initialBandRadius b) τ i)
    (hy : y∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M ∩
      initialArc (initialBandRadius b) τ i) :
    ε < dist y (x+n • (α:UnitAddCircle)) := by
  have hd : dist y x ≤ firstHigherWidth b M :=
    firstHigherCritical_exponential_base_width b α τ hb hτ hM hNR i hy.1 hx.1 hy.2 hx.2
  by_contra! hc
  have hdist : ‖n • (α:UnitAddCircle)‖ ≤ ε+firstHigherWidth b M := calc
    _ = dist (x+n • (α:UnitAddCircle)) x := by rw [dist_eq_norm,add_sub_cancel_left]
    _ ≤ dist (x+n • (α:UnitAddCircle)) y+dist y x := dist_triangle _ _ _
    _ ≤ _ := add_le_add (by rwa [dist_comm]) hd
  exact (hω n hn).not_ge (hdist.trans hgap)

def firstHigherAnchor (b α : ℝ) (a : Pos) (M : ℕ) (i : InitialArcLabel) (τ : ℝ) :
    UnitAddCircle := (firstHigherEndpoint b α a M i false τ:UnitAddCircle)

/-- The distance bound holds also from the actual left endpoint of the
lifted overlap, by passage to its closure. -/
theorem firstHigherAnchor_dist_le (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    (i : InitialArcLabel) {x : UnitAddCircle}
    (hx : x∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M ∩
      initialArc (initialBandRadius b) τ i) :
    dist (firstHigherAnchor b α (scaleAnisotropy b (by linarith)) M i τ) x ≤ firstHigherWidth b M := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := firstHigherArcLift b p M i
  have hsub : S ⊆ {u : ℝ | dist (u:UnitAddCircle) x≤firstHigherWidth b M} := by
    intro u hu
    exact firstHigherCritical_exponential_base_width b α τ hb hτ hM hNR i hu.2 hx.1
      ⟨u,hu.1,rfl⟩ hx.2
  have hc : IsClosed {u : ℝ | dist (u:UnitAddCircle) x≤firstHigherWidth b M} :=
    isClosed_le ((AddCircle.continuous_mk' 1).dist continuous_const) continuous_const
  obtain ⟨hS,hlr⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hNR i
  have hl : sInf S∈closure S := by
    change S=Ioo (sInf S) (sSup S) at hS
    have hcl : closure S=Icc (sInf S) (sSup S) :=
      (congrArg closure hS).trans (closure_Ioo (ne_of_lt hlr))
    rw [hcl]
    exact left_mem_Icc.mpr hlr.le
  exact (closure_minimal hsub hc) hl

def firstHigherAnchorDifference (b α : ℝ) (a : Pos) (M : ℕ)
    (i j : InitialArcLabel) (τ : ℝ) : ℝ :=
  firstHigherEndpoint b α a M j false τ-firstHigherEndpoint b α a M i false τ

theorem firstHigherAnchorDifference_expands (b α : ℝ) (hb : 24 ≤ b)
    (hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2)
    {M : ℕ} (hM : 0 < M) {U K : Set ℝ} (hU : IsOpen U) (hKU : K⊆U)
    (hK : Convex ℝ K) (hwin : U⊆initialTwistWindow)
    (hret : ∀ τ∈U, initialNoShortReturn b τ (α:UnitAddCircle) M)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j) :
    let f := firstHigherAnchorDifference b α (scaleAnisotropy b (by linarith)) M i j
    ∀ x∈K, ∀ y∈K, x≤y → initialVelocityMargin/2*(y-x)≤f y-f x := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let f := firstHigherAnchorDifference b α a M i j
  let e₁ := firstHigherEndpoint b α a M i false
  let e₂ := firstHigherEndpoint b α a M j false
  have hD (τ : ℝ) (hτ : τ∈U) : HasDerivAt f (deriv e₂ τ-deriv e₁ τ) τ := by
    obtain ⟨_,h₁,_⟩ := firstHigherEndpoint_velocity_close b α τ hb hM hU hτ hwin hret i false
    obtain ⟨_,h₂,_⟩ := firstHigherEndpoint_velocity_close b α τ hb hM hU hτ hwin hret j false
    exact h₂.differentiableAt.hasDerivAt.sub h₁.differentiableAt.hasDerivAt
  exact hK.mul_sub_le_image_sub_of_le_deriv
    (fun τ hτ => (hD τ (hKU hτ)).continuousAt.continuousWithinAt)
    (fun τ hτ => (hD τ (hKU (interior_subset hτ))).differentiableAt.differentiableWithinAt)
    (fun τ hτ => by
      have ht := hKU (interior_subset hτ)
      have hgap := firstHigherEndpoint_velocity_ordered b α τ hb hErr hM hU ht hwin hret
        hij false false
      rw [(hD τ ht).deriv]
      linarith only [hgap])

def firstHigherAnchorExclusion (b α : ℝ) (a : Pos) (M : ℕ) (K : Set ℝ)
    (v : UnitAddCircle) (R : ℝ) (i j : InitialArcLabel) : Set ℝ :=
  K ∩ {τ | dist (firstHigherAnchor b α a M j τ) (firstHigherAnchor b α a M i τ+v)≤R}

/-- Circle translates between different components cost at most
16R/η of twist measure on a convex surviving twist domain. -/
theorem firstHigherAnchorExclusion_volume_le (b α : ℝ) (hb : 24 ≤ b)
    (hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2)
    {M : ℕ} (hM : 0 < M) {U K : Set ℝ} (hU : IsOpen U) (hKU : K⊆U)
    (hK : Convex ℝ K) (hwin : U⊆initialTwistWindow)
    (hret : ∀ τ∈U, initialNoShortReturn b τ (α:UnitAddCircle) M)
    (v : UnitAddCircle) (R : ℝ) {i j : InitialArcLabel} (hij : i≠j) :
    volume (firstHigherAnchorExclusion b α (scaleAnisotropy b (by linarith)) M K v R i j)
      ≤ ENNReal.ofReal (16*R/initialVelocityMargin) := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  have hη : 0 < initialVelocityMargin/2 := by linarith only [initialVelocityMargin_pos]
  have hordered (v : UnitAddCircle) (i j : InitialArcLabel)
      (hij' : initialVelocityRank i < initialVelocityRank j) :
      volume (firstHigherAnchorExclusion b α a M K v R i j) ≤
        ENNReal.ofReal (16*R/initialVelocityMargin) := by
    have hv' : v∈((↑) : ℝ→UnitAddCircle) '' Icc 0 ((0:ℝ)+1) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    obtain ⟨t,ht,hv⟩ := hv'
    let f := firstHigherAnchorDifference b α a M i j
    let S (k : Fin 4) := realRecurrenceStrip K f (t+((k:ℝ)-2)) R
    have hfund (τ : ℝ) (hτ : τ∈K) (k : InitialArcLabel) :
        firstHigherEndpoint b α a M k false τ∈Ioo (-1/4:ℝ) (3/4) := by
      have ha := (firstHigherEndpoint_mem_and_zero b α τ hb (hwin (hKU hτ))
        hM (hret τ (hKU hτ)) k false).1
      have hδ := initialBandRadius_pos_le hb
      have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin (hKU hτ)) k false
      have hr := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin (hKU hτ)) k true
      exact ⟨hl.1.trans_lt ha.1,ha.2.trans_le hr.2⟩
    have hcover : firstHigherAnchorExclusion b α a M K v R i j ⊆ ⋃ k, S k := by
      rintro τ ⟨hτ,hclose⟩
      let z := f τ-t
      have hi := hfund τ hτ i
      have hj := hfund τ hτ j
      have hz₀ : -2≤z := by
        change -2≤(firstHigherEndpoint b α a M j false τ-firstHigherEndpoint b α a M i false τ)-t
        linarith only [hi.2,hj.1,ht.2]
      have hz₁ : z≤1 := by
        change (firstHigherEndpoint b α a M j false τ-firstHigherEndpoint b α a M i false τ)-t≤1
        linarith only [hi.1,hj.2,ht.1]
      have he : dist (firstHigherAnchor b α a M j τ) (firstHigherAnchor b α a M i τ+v) =
          |z-(round z:ℝ)| := by
        rw [dist_eq_norm]
        have hq : firstHigherAnchor b α a M j τ-(firstHigherAnchor b α a M i τ+v) =
            (z:UnitAddCircle) := by
          simp only [firstHigherAnchor,z,f,firstHigherAnchorDifference,← hv,AddCircle.coe_sub]
          abel
        rw [hq,AddCircle.norm_eq]
        simp
      obtain ⟨k,hk⟩ := rounded_bounded_lift hz₀ hz₁
      change dist (firstHigherAnchor b α a M j τ) (firstHigherAnchor b α a M i τ+v)≤R at hclose
      rw [he,hk] at hclose
      exact mem_iUnion.mpr ⟨k,hτ,by simpa only [z,sub_sub] using hclose⟩
    have hsum : (∑ k : Fin 4, ENNReal.ofReal (2*R/(initialVelocityMargin/2))) =
        ENNReal.ofReal (16*R/initialVelocityMargin) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (4:ℝ≥0∞)*ENNReal.ofReal (2*R/(initialVelocityMargin/2))=_
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1
      ring
    refine (measure_mono hcover).trans ((measure_iUnion_fintype_le volume S).trans ?_)
    rw [← hsum]
    apply Finset.sum_le_sum
    intro k _
    exact realRecurrenceStrip_volume_le hη _
      (firstHigherAnchorDifference_expands b α hb hErr hM hU hKU hK hwin hret hij')
  have hinj : ∀ x y : InitialArcLabel, initialVelocityRank x=initialVelocityRank y → x=y := by
    decide +kernel
  rcases lt_or_gt_of_ne (fun h => hij (hinj i j h)) with h | h
  · exact hordered v i j h
  · have he : firstHigherAnchorExclusion b α a M K v R i j =
        firstHigherAnchorExclusion b α a M K (-v) R j i := by
      ext τ
      change (_ ∧ dist (firstHigherAnchor b α a M j τ) (firstHigherAnchor b α a M i τ+v)≤R) ↔
        (_ ∧ dist (firstHigherAnchor b α a M i τ) (firstHigherAnchor b α a M j τ+ -v)≤R)
      rw [← dist_add_right (firstHigherAnchor b α a M j τ) (firstHigherAnchor b α a M i τ+v) (-v),
        add_neg_cancel_right,dist_comm]
    rw [he]
    exact hordered (-v) j i h

/-- Any actual near return between different projected components puts
their anchors within the desired margin plus two component widths. -/
theorem firstHigher_cross_return_mem_exclusion (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hret : initialNoShortReturn b τ (α:UnitAddCircle) M)
    {K : Set ℝ} (hK : τ∈K) (v : UnitAddCircle) {ε : ℝ} (i j : InitialArcLabel)
    {x y : UnitAddCircle}
    (hx : x∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M ∩
      initialArc (initialBandRadius b) τ i)
    (hy : y∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M ∩
      initialArc (initialBandRadius b) τ j)
    (hxy : dist y (x+v)≤ε) :
    τ∈firstHigherAnchorExclusion b α (scaleAnisotropy b (by linarith)) M K v
      (ε+2*firstHigherWidth b M) i j := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let X := firstHigherAnchor b α a M i τ
  let Y := firstHigherAnchor b α a M j τ
  refine ⟨hK,?_⟩
  change dist Y (X+v)≤ε+2*firstHigherWidth b M
  have hX : dist X x≤firstHigherWidth b M := firstHigherAnchor_dist_le b α τ hb hτ hM hret i hx
  have hY : dist Y y≤firstHigherWidth b M := firstHigherAnchor_dist_le b α τ hb hτ hM hret j hy
  have hd : dist (x+v) (X+v)≤firstHigherWidth b M := by rwa [dist_add_right,dist_comm]
  have h := (dist_triangle Y y (X+v)).trans
    (add_le_add hY ((dist_triangle y (x+v) (X+v)).trans (add_le_add hxy hd)))
  linarith only [h]

#print axioms firstHigherCritical_no_same_return
#print axioms firstHigherAnchor_dist_le
#print axioms firstHigherAnchorDifference_expands
#print axioms firstHigherAnchorExclusion_volume_le
#print axioms firstHigher_cross_return_mem_exclusion

end
end AutonomousStrange.BaseProjective
