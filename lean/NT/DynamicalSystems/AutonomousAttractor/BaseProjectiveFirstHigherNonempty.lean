import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripAngle

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

def firstForwardCenterSeed (p : Parameter) (M : ℕ) (θ : UnitAddCircle) : Torus :=
  (backPhaseOrbit p θ (M-1),((1/2:ℝ):UnitAddCircle))

def firstBackwardCenterSeed (p : Parameter) (M : ℕ) (θ : UnitAddCircle) : Torus :=
  (phaseOrbit p θ (M+1),0)

def firstForwardCenter (p : Parameter) (M : ℕ) (θ : UnitAddCircle) : Torus :=
  ((baseReturn p)^[M-1]) (firstForwardCenterSeed p M θ)

def firstBackwardCenter (p : Parameter) (M : ℕ) (θ : UnitAddCircle) : Torus :=
  ((baseReturn p).symm^[M]) (firstBackwardCenterSeed p M θ)

@[simp] theorem firstForwardCenter_phase (p : Parameter) (M : ℕ) (θ : UnitAddCircle) :
    (firstForwardCenter p M θ).1=θ := by
  rw [firstForwardCenter,baseReturn_first_iterate]
  simp [firstForwardCenterSeed,backPhaseOrbit]

@[simp] theorem firstBackwardCenter_phase (p : Parameter) (M : ℕ) (θ : UnitAddCircle) :
    (firstBackwardCenter p M θ).1=θ+(p.1:UnitAddCircle) := by
  rw [firstBackwardCenter,baseReturn_symm_first_iterate]
  simp only [firstBackwardCenterSeed,phaseOrbit,backPhaseOrbit,succ_nsmul]
  abel

theorem firstForwardCenter_continuous (p : Parameter) (M : ℕ) :
    Continuous (firstForwardCenter p M) :=
  ((baseReturn p).continuous.iterate _).comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)

theorem firstBackwardCenter_continuous (p : Parameter) (M : ℕ) :
    Continuous (firstBackwardCenter p M) :=
  ((baseReturn p).symm.continuous.iterate _).comp
    ((continuous_id.add continuous_const).prodMk continuous_const)

private theorem forwardCenter_in_C (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ) (M : ℕ)
    (h : initialNoShortReturn b τ (α:UnitAddCircle) M) {θ : UnitAddCircle}
    (hθ : θ∈firstCritical b τ) :
    (firstForwardCenter (α,scaleAnisotropy b hb,τ) M θ).2∈firstContracting b := by
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  have hhalf : ((1/2:ℝ):UnitAddCircle)∈firstContracting b :=
    interior_subset (firstContracting_half_interior b (by linarith only [h₄]))
  have hseed : firstForwardCenterSeed p M θ∈firstForwardSeed b p M := by
    refine ⟨?_,hhalf⟩
    simpa [firstForwardCenterSeed,phaseOrbit,backPhaseOrbit,p] using hθ
  exact (firstStrip_forward_orbit b hb h₄ α τ _ (M-1)
    (fun _ hk => forwardSeed_avoids_before b p h hseed hk) hhalf hhalf).1

private theorem backwardCenter_in_E (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ) (M : ℕ)
    (h : initialNoShortReturn b τ (α:UnitAddCircle) M) {θ : UnitAddCircle}
    (hθ : θ∈firstCritical b τ) :
    (firstBackwardCenter (α,scaleAnisotropy b hb,τ) M θ).2∈firstExpanding b := by
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  have hzero : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b hb)
  have hseed : firstBackwardCenterSeed p M θ∈firstBackwardSeed b p M := by
    refine ⟨?_,hzero⟩
    simpa [firstBackwardCenterSeed,phaseOrbit,backPhaseOrbit,p] using hθ
  exact (firstStrip_backward_orbit b hb h₄ α τ _ M
    (fun _ hk => backwardSeed_avoids_inputs b p h hseed hk) hzero hzero).1

/-- The actual two center fibers cross over some phase in each
initial critical arc. The proof only needs initial slow recurrence,
since all earlier forward and later inverse inputs are trapped. -/
theorem firstHigher_center_crossing (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (M : ℕ) (h : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ∃ θ∈initialArc (initialBandRadius b) τ i,
      baseReturn p (firstForwardCenter p M θ)=firstBackwardCenter p M θ := by
  have hb₀ : 0 < b := by linarith
  have h₄ : 4 ≤ b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let d := initialBandRadius b
  let e := firstStripAngleSize b
  let D := (d+2*e)/2
  have hd := initialBandRadius_pos_le hb
  have he : 0 < e := by
    change 0 < (b⁻¹)^3/2
    positivity
  have hgap : 2*e < d := firstStripAngleSize_lt_band_half hb
  have hD₀ : 2*e < D := by dsimp [D]; linarith
  have hD₁ : D < d := by dsimp [D]; linarith
  have hD : 0 < D := by linarith
  let θ (s : ℝ) := initialArc_phaseAtLevel i (initialLevel i.1 τ+s)
  let A (s : ℝ) := firstForwardCenter p M (θ s)
  let B (s : ℝ) := firstBackwardCenter p M (θ s)
  let aTilt (s : ℝ) := smallAngleLift (stretch p.2.1 (A s).2-((1/2:ℝ):UnitAddCircle))
  let bLift (s : ℝ) := smallAngleLift (B s).2
  have hθ (s : ℝ) (hs : s∈Icc (-D) D) :
      θ s∈initialArc d τ i ∧ BaseSine.sine (θ s)=initialLevel i.1 τ+s := by
    exact initialArc_phaseAtLevel_spec hd.1.le hd.2 hτ i
      ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hθc (s : ℝ) (hs : s∈Icc (-D) D) : θ s∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,(hθ s hs).1⟩
  have ha (s : ℝ) (hs : s∈Icc (-D) D) :
      (aTilt s:UnitAddCircle)=stretch p.2.1 (A s).2-((1/2:ℝ):UnitAddCircle) ∧ |aTilt s| ≤ e := by
    have hc := forwardCenter_in_C b hb₀ h₄ α τ M h (hθc s hs)
    apply smallAngleLift_exact (firstStripAngleSize_lt_quarter hb)
    rw [dist_zero_right,← dist_eq_norm]
    exact firstContracting_stretch_dist_half b hb₀ hc
  have hbL (s : ℝ) (hs : s∈Icc (-D) D) :
      (bLift s:UnitAddCircle)=(B s).2 ∧ |bLift s| ≤ e :=
    smallAngleLift_exact (firstStripAngleSize_lt_quarter hb)
      (firstExpanding_dist_zero b hb₀ (backwardCenter_in_E b hb₀ h₄ α τ M h (hθc s hs)))
  have hθcont : Continuous θ :=
    (initialArc_phaseAtLevel_continuous i).comp (continuous_const.add continuous_id)
  have hAc : Continuous A := (firstForwardCenter_continuous p M).comp hθcont
  have hBc : Continuous B := (firstBackwardCenter_continuous p M).comp hθcont
  have hAc' : Continuous aTilt := smallAngleLift_continuous.comp
    (((stretch p.2.1).continuous.comp hAc.snd).sub continuous_const)
  have hBc' : Continuous bLift := smallAngleLift_continuous.comp hBc.snd
  let g (s : ℝ) := s+aTilt s-bLift s
  have hg : Continuous g := (continuous_id.add hAc').sub hBc'
  have hs₀ : -D ≤ D := by linarith
  have hlo : g (-D) ≤ 0 := by
    have ha' := abs_le.mp (ha (-D) (left_mem_Icc.mpr hs₀)).2
    have hb' := abs_le.mp (hbL (-D) (left_mem_Icc.mpr hs₀)).2
    dsimp [g]
    linarith [ha'.2,hb'.1]
  have hhi : 0 ≤ g D := by
    have ha' := abs_le.mp (ha D (right_mem_Icc.mpr hs₀)).2
    have hb' := abs_le.mp (hbL D (right_mem_Icc.mpr hs₀)).2
    dsimp [g]
    linarith [ha'.1,hb'.2]
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc hs₀ hg.continuousOn (show 0∈Icc (g (-D)) (g D) from ⟨hlo,hhi⟩)
  refine ⟨θ s,(hθ s hs).1,?_⟩
  change baseReturn p (A s)=B s
  apply Prod.ext
  · change (A s).1+(p.1:UnitAddCircle)=(B s).1
    simp only [A,B,firstForwardCenter_phase,firstBackwardCenter_phase]
  · have hl : ((s+aTilt s:ℝ):UnitAddCircle)=(B s).2 := by
      have heq' : s+aTilt s=bLift s := sub_eq_zero.mp heq
      rw [heq',(hbL s hs).1]
    have hstretch : stretch p.2.1 (A s).2 =
        (aTilt s:UnitAddCircle)+((1/2:ℝ):UnitAddCircle) :=
      eq_add_of_sub_eq (ha s hs).1.symm
    have hhalf : ((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle)=0 := by
      simpa only [two_nsmul] using BaseSine.two_mul_half
    change stretch p.2.1 (A s).2+(BaseSine.sine (A s).1:UnitAddCircle)+(τ:UnitAddCircle)=(B s).2
    rw [hstretch,show (A s).1=θ s from firstForwardCenter_phase p M (θ s),(hθ s hs).2,
      add_assoc,initialLevel_shift,← hl,AddCircle.coe_add]
    calc
      _ = (((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle))+
        ((s:UnitAddCircle)+(aTilt s:UnitAddCircle)) := by abel
      _ = _ := by rw [hhalf,zero_add]

private theorem iterate_isOpenMap {X : Type*} [TopologicalSpace X] {f : X → X} (hf : IsOpenMap f) :
    ∀ n : ℕ, IsOpenMap (f^[n]) := by
  intro n
  induction n with
  | zero =>
    change IsOpenMap id
    intro s hs
    rwa [Set.image_id]
  | succ n ih =>
    have he : f^[n+1]=f∘f^[n] := funext (fun x => iterate_succ_apply' f n x)
    rw [he]
    exact hf.comp ih

/-- The actual critical overlap is not merely nonempty. A point from
each matched pair of interior seeds projects into the interior of C₀'s
base projection, so I₁ meets every initial component. -/
theorem firstHigherCritical_meets_initialArc (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (M : ℕ) (h : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    (firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i).Nonempty := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  obtain ⟨θ,hθ,hmatch⟩ := firstHigher_center_crossing b α τ hb hτ M h i
  have hθ' : θ∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,hθ⟩
  let A : Set Torus := {z | phaseOrbit p z.1 (M-1)∈firstCritical b τ ∧ z.2∈interior (firstContracting b)}
  let B : Set Torus := {z | backPhaseOrbit p z.1 (M+1)∈firstCritical b τ ∧ z.2∈interior (firstExpanding b)}
  let C := ((baseReturn p)^[M-1]) '' A ∩ ((baseReturn p).symm^[M+1]) '' B
  have hOpenA : IsOpen A :=
    ((firstCritical_isOpen b τ).preimage (continuous_fst.add continuous_const)).inter
      (isOpen_interior.preimage continuous_snd)
  have hOpenB : IsOpen B :=
    ((firstCritical_isOpen b τ).preimage (continuous_fst.sub continuous_const)).inter
      (isOpen_interior.preimage continuous_snd)
  have hOpenC : IsOpen C :=
    (iterate_isOpenMap (baseReturn p).isOpenMap _ _ hOpenA).inter
      (iterate_isOpenMap (baseReturn p).symm.isOpenMap _ _ hOpenB)
  have hsub : C ⊆ firstOverlap b p M :=
    inter_subset_inter (image_mono (fun _ hz => ⟨hz.1,interior_subset hz.2⟩))
      (image_mono (fun _ hz => ⟨hz.1,interior_subset hz.2⟩))
  have hA : firstForwardCenterSeed p M θ∈A := by
    refine ⟨?_,firstContracting_half_interior b (by linarith only [hb])⟩
    simpa [firstForwardCenterSeed,phaseOrbit,backPhaseOrbit] using hθ'
  have hB : firstBackwardCenterSeed p M θ∈B := by
    refine ⟨?_,firstExpanding_zero_interior b hb₀⟩
    simpa [firstBackwardCenterSeed,phaseOrbit,backPhaseOrbit] using hθ'
  let z := firstForwardCenter p M θ
  have hzA : z∈((baseReturn p)^[M-1]) '' A := ⟨_,hA,rfl⟩
  have hzB : z∈((baseReturn p).symm^[M+1]) '' B := by
    refine ⟨_,hB,?_⟩
    rw [iterate_succ_apply']
    change (baseReturn p).symm (firstBackwardCenter p M θ)=z
    rw [← hmatch,(baseReturn p).symm_apply_apply]
  have hz : θ∈Prod.fst '' C := ⟨z,⟨hzA,hzB⟩,firstForwardCenter_phase p M θ⟩
  exact ⟨θ,interior_maximal (image_mono hsub) (isOpenMap_fst _ hOpenC) hz,hθ⟩

#print axioms firstHigher_center_crossing
#print axioms firstHigherCritical_meets_initialArc

end
end AutonomousStrange.BaseProjective
