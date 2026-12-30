import NT.DynamicalSystems.BasinCrisis.NormalizedPostcriticalLift

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

theorem quotientPhysicalLift_eqOn_height_band
    {L G : LiftState→LiftState} {degreeL degreeG : ℤ}
    (hL : ExactPhysicalDeck L degreeL) (hG : ExactPhysicalDeck G degreeG)
    {lo hi : ℝ} (hEq : ∀ p : LiftState, p.2.2∈Icc lo hi → L p=G p) :
    EqOn (quotientPhysicalLift L) (quotientPhysicalLift G) (physicalWindow lo hi) := by
  intro p hp
  obtain ⟨q,rfl⟩ := liftProjection_openQuotient.surjective p
  rw [← quotientPhysicalLift_semiconj hL q,← quotientPhysicalLift_semiconj hG q,hEq q hp]

theorem iterate_eqOn_of_invariant {X : Type*} {G F : X→X} {s : Set X}
    (hEq : EqOn G F s) (hIn : MapsTo F s s) (n : ℕ) :
    EqOn (G^[n]) (F^[n]) s := by
  induction n with
  | zero => intro p hp; rfl
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih hp]
    exact hEq (hIn.iterate n hp)

theorem referenceRealLift_fderiv_independent_angle (k : ℕ) (δ ν ε η μ : ℝ) (p : LiftState) :
    fderiv ℝ (referenceRealLift k δ ν ε η μ) p=
      fderiv ℝ (referenceRealLift k δ 0 ε η μ) p := by
  have e : referenceRealLift k δ ν ε η μ =
      fun q => referenceRealLift k δ 0 ε η μ q+(0,ν,0) := by
    funext q
    unfold referenceRealLift referenceCenterLift
    apply Prod.ext
    · change (4*(k:ℝ)+1)*q.1=(4*(k:ℝ)+1)*q.1+0
      rw [add_zero]
    · apply Prod.ext
      · simp only [Prod.snd_add,Prod.fst_add,add_zero]
        ring
      · simp only [Prod.snd_add,add_zero]
  rw [e,fderiv_add_const]

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

set_option maxHeartbeats 2800000 in
/-- Almost-sure low-band capture for the original normalized
postcritical map. The local descent is obtained from the continued
circle and the measured centre jets, while the outer and cone
budgets use the same original lift throughout the physical band. -/
theorem actual_normalized_postcritical_low_capture_uniform (δ : ℝ) {ε η ρ : ℝ}
    (param : GoodParameters ε η ρ) :
    ∃ (r : ℝ) (k₀ : ℕ) (dOut : ℝ), 0< r ∧ r≤ 1 ∧ 0< dOut ∧
      ∀ k≥k₀, ∀ {s α D : ℝ} {x : NewtonLimitState s}, ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)),
      ∀ (Y : x.AnalyticRead) (hs : 0< s) (hd : D< 1), x.Real →
      ∀ (hRoom : dist x (newtonActiveSeed s α)≤ D), newtonAxisJetFactor 3 s*D≤ 1/2 →
      ∀ (L : PhysicalSheetInput→LiftState) (w τ : ℝ)
        (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ),
        ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L) →
        (∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z) →
        (∀ p : PhysicalSheetInput, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) →
        (∀ p : PhysicalSheetInput, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
        (∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1) →
        (∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) →
        let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
        let μc := Y.criticalHeightParameter
        let ν := Y.criticalAngleParameter
        let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
        (∀ θ, HasDerivAt (physicalCenterHeight T ν μc θ) 1 0) →
        ∀ μ e : ℝ, μc< μ → 0≤ e → e< ε →
        D+max (Real.exp D*2) (μ-μc)< b.rIn →
        (∀ θ z, |z|≤ r →
          ‖iteratedFDeriv ℝ 2 (T-R) (physicalCenterInput μc ν θ z)‖≤ e) →
        (∀ θ z u, |z|≤ r → u∈Icc μc μ →
          let p := physicalCenterInput u ν θ z
          ‖fderiv ℝ T p-fderiv ℝ R p‖≤ e) →
        let G := Y.frozenNormalizedLift hs hd hRoom L S.graph μ
        (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
          ‖G p-referenceRealLift k δ ν ε η 0 p‖≤ dOut) →
        (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
          ‖fderiv ℝ G p-fderiv ℝ (referenceRealLift k δ ν ε η 0) p‖≤ 1) →
        let F := quotientPhysicalLift G
        (∃ N : ℕ, ∃ U : Set Circle, IsOpen U ∧ 0∈U ∧
          ∀ p∈physicalWindow (-2) 2, p.1∈U → ∃ n≤ N, (F^[n]) p∈lowBand) ∧
        (∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow (-2) 2)),
          ∃ N : ℕ, ∀ n≥N, (F^[n]) p∈lowBand) := by
  obtain ⟨r,hr,hr₁,hCompare⟩ := physical_center_fold_comparisons
  obtain ⟨k₀,hCone⟩ := reference_lift_robust_cone δ 0 ε η 0 (-2) 2
  obtain ⟨dOut,hdOut,hOuter⟩ := exists_postcritical_outer_margins param hr hr₁
  refine ⟨r,k₀,dOut,hr,hr₁,hdOut,?_⟩
  intro k hk s α D x b Y hs hd hReal hRoom hSmall L w τ S hF hg hX hΘ hS hK
  dsimp only
  intro hUnit μ e hAfter he heε hWidth h2 h1 h0 hNear
  let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
  let L' := physicalSlabLocalLift k δ ε η b L
  let U := Y.normalizedPhysicalChart hs hd hRoom L' S.graph
  let μc := Y.criticalHeightParameter
  let ν := Y.criticalAngleParameter
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let J := Y.frozenNormalizedLift hs hd hRoom L' S.graph μ
  let G := Y.frozenNormalizedLift hs hd hRoom L S.graph μ
  have hUc : ContDiff ℝ 2 U := by
    obtain ⟨hP,hQ,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
    have h3 : ContDiff ℝ 3 U := by
      unfold U normalizedPhysicalChart
      exact hQ.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) S.smooth).comp hP)
    exact h3.of_le (by norm_num)
  have hJc : ContDiff ℝ 2 J := (Y.frozenNormalizedLift_contDiff hs hd hReal hRoom hSmall hF S.smooth μ).of_le
    (by norm_num)
  have hOuterRad : b.rOut < b.rOut+1 := by linarith
  have hDX := physicalSlabLocalLift_horizontal_deck k δ ε η b hOuterRad L (fun p _ => hX p)
  have hDΘ := physicalSlabLocalLift_phase_deck k δ ε η b hOuterRad L (fun p _ => hΘ p)
  have hX' (p : PhysicalSheetInput) : L' (p+(0,1))=L' p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hDX p
  have hX₀ (p : PhysicalSheetInput) : L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hX p
  have hDeckJ := Y.frozenNormalizedLift_exact_deck hs hd hRoom L' S.graph (4*(k:ℤ)+1) μ hg hX' hDΘ
  have hDeckG := Y.frozenNormalizedLift_exact_deck hs hd hRoom L S.graph (4*(k:ℤ)+1) μ hg hX₀
    (physicalSheetMap_phase_unit_of_lift hΘ)
  have hGerm (p : LiftState) (hp : p.2.2∈Icc (-2:ℝ) 2) : J =ᶠ[𝓝 p] G :=
    Y.frozenNormalizedLift_physicalBand_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η)
      b hs hd hReal hRoom L S.graph S.smooth.continuous μ
      (by simpa only [μc,abs_of_nonneg (sub_nonneg.mpr hAfter.le)] using hWidth) p hp
  have hJ0 (p : LiftState) (hp : p.2.2∈Icc (-2:ℝ) 2) : ‖J p-referenceRealLift k δ ν ε η 0 p‖≤ dOut := by
    rw [(hGerm p hp).eq_of_nhds]
    exact h0 p hp
  have hJ1 (p : LiftState) (hp : p.2.2∈Icc (-2:ℝ) 2) :
      ‖fderiv ℝ J p-fderiv ℝ (referenceRealLift k δ 0 ε η 0) p‖≤ 1 := by
    rw [(hGerm p hp).fderiv_eq,← referenceRealLift_fderiv_independent_angle k δ ν ε η 0 p]
    exact hNear p hp
  have hCenter (θ z u : ℝ) (hz : |z|≤ r) (hu : u∈Icc μc μ) :
      U =ᶠ[𝓝 (physicalCenterInput u ν θ z)] T := by
    have hz₂ : |z|≤ 2 := hz.trans (hr₁.trans (by norm_num))
    have hμ : |u-μc|≤ μ-μc := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith only [hu.2]
    have hW : D+max (Real.exp D*|z|) |u-μc|< b.rIn :=
      (add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left hz₂ (Real.exp_nonneg D)) hμ) D).trans_lt hWidth
    exact Y.normalizedPhysicalChart_varyHeight_germ b hs hd hReal hRoom L S.graph S.smooth.continuous
      (physicalCenterInput u ν θ z) rfl hW
  have hu₀ : μc∈Icc μc μ := ⟨le_rfl,hAfter.le⟩
  have hzero (θ : ℝ) : physicalCenterHeight U ν μc θ 0=0 := by
    have hT0 : physicalCenterHeight T ν μc θ 0=0 :=
      congrArg (fun p : PhysicalSheetInput => p.1.1.2)
        (Y.normalizedPhysicalChart_axis_rotation hs hd hRoom L S.graph S.smooth.continuous hS hK θ)
    unfold physicalCenterHeight at hT0 ⊢
    rw [(hCenter θ 0 μc (by simpa using hr.le) hu₀).eq_of_nhds]
    exact hT0
  have htan (θ : ℝ) : deriv (physicalCenterHeight U ν μc θ) 0=1 := by
    let p := physicalCenterInput μc ν θ
    have hp : Continuous p := by unfold p physicalCenterInput; fun_prop
    have he : physicalCenterHeight U ν μc θ =ᶠ[𝓝 0] physicalCenterHeight T ν μc θ := by
      filter_upwards [(hCenter θ 0 μc (by simpa using hr.le) hu₀).comp_tendsto
        (show Tendsto p (𝓝 0) (𝓝 (p 0)) from hp.continuousAt)] with y hy
      exact congrArg (fun z : PhysicalSheetInput => z.1.1.2) hy
    rw [he.deriv_eq]
    exact (hUnit θ).deriv
  have hU₂ (θ z : ℝ) (hz : |z|≤ r) :
      ‖iteratedFDeriv ℝ 2 (U-R) (physicalCenterInput μc ν θ z)‖≤ e := by
    have hh : (U-R) =ᶠ[𝓝 (physicalCenterInput μc ν θ z)] (T-R) :=
      (hCenter θ z μc hz hu₀).sub EventuallyEq.rfl
    rw [(hh.iteratedFDeriv ℝ 2).eq_of_nhds]
    exact h2 θ z hz
  have hU₁ (θ z u : ℝ) (hz : |z|≤ r) (hu : u∈Icc (min μ μc) (max μ μc)) :
      let p := physicalCenterInput u ν θ z
      ‖fderiv ℝ U p-fderiv ℝ R p‖≤ e := by
    dsimp only
    rw [min_eq_right hAfter.le,max_eq_left hAfter.le] at hu
    rw [(hCenter θ z u hz hu).fderiv_eq]
    exact h1 θ z u hz hu
  obtain ⟨_,hDrift⟩ := hCompare U hUc k δ ε η ν μc μ e he heε hzero htan hU₂ hU₁
  let dIn := (ε-e)*(μ-μc)
  have hdIn : 0< dIn := mul_pos (sub_pos.mpr heε) (sub_pos.mpr hAfter)
  have hInner (θ z : ℝ) (_ : z∈Icc lowTop 2) (hz : |z|≤ r) :
      (J (0,θ,z)).2.2≤ z-dIn := by
    have hh := (hDrift hAfter.le θ z hz).2
    change (J (0,θ,z)).2.2-z≤-(ε-e)*(μ-μc)-((ε-e)/2)*z^2 at hh
    change (J (0,θ,z)).2.2≤ z-(ε-e)*(μ-μc)
    have hpos : 0≤(ε-e)/2*z^2 := mul_nonneg (div_nonneg (sub_nonneg.mpr heε.le) (by norm_num)) (sq_nonneg _)
    linarith only [hh,hpos]
  let M := hOuter k δ ν J hJ0
  obtain ⟨B,H,hCone'⟩ := hCone k hk J hJc hDeckJ.equivariant hJ1
  obtain ⟨hTube,hAE⟩ := postcritical_lowBand_capture J hJc hDeckJ hdOut hdIn M
    (fun θ z _ => Y.frozenNormalizedLift_sheet hs hd hRoom S μ θ z) hInner hCone'
  have hEq : EqOn (quotientPhysicalLift G) (quotientPhysicalLift J) (physicalWindow (-2) 2) :=
    quotientPhysicalLift_eqOn_height_band hDeckG hDeckJ (fun p hp => (hGerm p hp).eq_of_nhds.symm)
  have hIn := (postcritical_outer_margins_descend (quotientPhysicalLift_semiconj hDeckJ) M).1
  have hOrbits (n : ℕ) := iterate_eqOn_of_invariant hEq hIn n
  refine ⟨?_,?_⟩
  · obtain ⟨N,V,hV,hV₀,ht⟩ := hTube
    refine ⟨N,V,hV,hV₀,fun p hp hV' => ?_⟩
    obtain ⟨n,hn,h⟩ := ht p hp hV'
    exact ⟨n,hn,(hOrbits n hp).symm ▸ h⟩
  · have hMem : ∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow (-2) 2)),
        p∈physicalWindow (-2) 2 :=
      ae_restrict_mem (measurableSet_Icc.preimage (measurable_snd.comp measurable_snd))
    filter_upwards [hAE,hMem] with p hp hW
    obtain ⟨N,hN⟩ := hp
    exact ⟨N,fun n hn => (hOrbits n hW).symm ▸ hN n hn⟩

set_option maxHeartbeats 2800000 in
/-- Almost-sure low-band capture for the original normalized
postcritical map. The local descent is obtained from the continued
circle and the measured centre jets, while the outer and cone
budgets use the same original lift throughout the physical band. -/
theorem actual_normalized_postcritical_low_capture (δ : ℝ) {ε η ρ : ℝ}
    (param : GoodParameters ε η ρ) :
    ∃ (r : ℝ) (k₀ : ℕ) (dOut : ℝ), 0< r ∧ r≤ 1 ∧ 0< dOut ∧
      ∀ k≥k₀, ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)),
      ∀ (Y : x.AnalyticRead) (hs : 0< s) (hd : D< 1), x.Real →
      ∀ (hRoom : dist x (newtonActiveSeed s α)≤ D), newtonAxisJetFactor 3 s*D≤ 1/2 →
      ∀ (L : PhysicalSheetInput→LiftState) (w τ : ℝ)
        (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ),
        ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L) →
        (∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z) →
        (∀ p : PhysicalSheetInput, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) →
        (∀ p : PhysicalSheetInput, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
        (∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1) →
        (∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) →
        let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
        let μc := Y.criticalHeightParameter
        let ν := Y.criticalAngleParameter
        let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
        (∀ θ, HasDerivAt (physicalCenterHeight T ν μc θ) 1 0) →
        ∀ μ e : ℝ, μc< μ → 0≤ e → e< ε →
        D+max (Real.exp D*2) (μ-μc)< b.rIn →
        (∀ θ z, |z|≤ r →
          ‖iteratedFDeriv ℝ 2 (T-R) (physicalCenterInput μc ν θ z)‖≤ e) →
        (∀ θ z u, |z|≤ r → u∈Icc μc μ →
          let p := physicalCenterInput u ν θ z
          ‖fderiv ℝ T p-fderiv ℝ R p‖≤ e) →
        let G := Y.frozenNormalizedLift hs hd hRoom L S.graph μ
        (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
          ‖G p-referenceRealLift k δ ν ε η 0 p‖≤ dOut) →
        (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
          ‖fderiv ℝ G p-fderiv ℝ (referenceRealLift k δ ν ε η 0) p‖≤ 1) →
        let F := quotientPhysicalLift G
        (∃ N : ℕ, ∃ U : Set Circle, IsOpen U ∧ 0∈U ∧
          ∀ p∈physicalWindow (-2) 2, p.1∈U → ∃ n≤ N, (F^[n]) p∈lowBand) ∧
        (∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow (-2) 2)),
          ∃ N : ℕ, ∀ n≥N, (F^[n]) p∈lowBand) := by
  obtain ⟨r,k₀,dOut,hr,hr₁,hdOut,h⟩ := actual_normalized_postcritical_low_capture_uniform δ param
  exact ⟨r,k₀,dOut,hr,hr₁,hdOut,fun k hk => h k hk⟩

#print axioms actual_normalized_postcritical_low_capture
#print axioms actual_normalized_postcritical_low_capture_uniform

end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end
end BasinCrisis
