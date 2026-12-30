import NT.DynamicalSystems.BasinCrisis.NewtonNormalizedCubicComparison
import NT.DynamicalSystems.BasinCrisis.FrozenReferenceParameters

namespace BasinCrisis

open Set Function Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

theorem radial_global_abs_bound (z : ℝ) : |radial z| ≤ 4/Real.sin 1 := by
  have hcos : |1-Real.cos z|≤2 := by
    have hh := (abs_sub (1:ℝ) (Real.cos z)).trans (add_le_add (le_refl |(1:ℝ)|) (Real.abs_cos_le_one z))
    simpa only [abs_one,one_add_one_eq_two] using hh
  rw [radial,abs_div,abs_of_pos sin_one_pos,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  apply div_le_div_of_nonneg_right _ sin_one_pos.le
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hcos (by norm_num)) (Real.abs_sin_le_one _)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem physical_reference_height_abs_le (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput)
    {Z U : ℝ} (hZ : |p.1.1.2|≤Z) (hU : |p.1.2.1|≤U) :
    |(physicalSheetMap (physicalReferenceFamily k δ ε η) p).1.1.2|≤
      Z+|ε| *(4/Real.sin 1+(2*|η|+U)) := by
  let z := p.1.1.2
  let t := Real.cos (2*Real.pi*p.2)
  let μ := p.1.2.1
  change |z-ε*radial z+ε*(η*(1-t)-μ)|≤_
  have ht : |1-t|≤2 := by
    have hh := (abs_sub (1:ℝ) t).trans (add_le_add (le_refl |(1:ℝ)|) (Real.abs_cos_le_one _))
    simpa only [abs_one,one_add_one_eq_two] using hh
  have he : |η*(1-t)|≤2*|η| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg η)).trans_eq (mul_comm _ _)
  have hF : |η*(1-t)-μ|≤2*|η|+U := (abs_sub _ _).trans (add_le_add he hU)
  have hε : |ε*radial z|≤|ε| *(4/Real.sin 1) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (radial_global_abs_bound z) (abs_nonneg ε)
  have hD : |z-ε*radial z|≤Z+|ε| *(4/Real.sin 1) := (abs_sub _ _).trans (add_le_add hZ hε)
  have hE : |ε*(η*(1-t)-μ)|≤|ε| *(2*|η|+U) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hF (abs_nonneg ε)
  exact ((abs_add_le _ _).trans (add_le_add hD hE)).trans_eq (by ring)

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- The original physical band input is inside the unmodified
slab once its height and passive parameter excursions fit. -/
theorem packed_input_mem_local_slab
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) {r : ℝ} (p : PhysicalSheetInput)
    (hν : p.1.2.2=Y.criticalAngleParameter)
    (hWidth : D+max (Real.exp D*|p.1.1.2|) |p.1.2.1-Y.criticalHeightParameter|<r) :
    phaseHeightPack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale p ∈
      physicalLocalCylinder (0,(0,α)) r := by
  let Q := physicalSheetSlabProjection
  let q0 : PhysicalSheetSlabCoordinates := (0,(0,α))
  let θ := p.1.1.1
  let P := phaseHeightPack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale
  have ep : Q (P p)=(Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*p.1.1.2,p.1.2) := rfl
  have ec : Q (Y.physicalCircleInput θ)=
      (Y.criticalHeight θ,(Y.criticalHeightParameter,Y.criticalAngleParameter)) := rfl
  have hbase : dist (Q (Y.physicalCircleInput θ)) q0≤D := by
    by_contra! h
    have hlt := Y.physicalCircle_in_local_slab hs hReal hRoom h θ
    exact (lt_irrefl _) (show dist (Q (Y.physicalCircleInput θ)) q0 <
      dist (Q (Y.physicalCircleInput θ)) q0 from hlt)
  have hScale : Real.exp (Y.criticalLogScale θ)≤Real.exp D := by
    have hu := (newtonActive_dist_components hRoom).2.2.1
    change ‖x.2.2.1-0‖≤D at hu
    rw [sub_zero,←Y.scale] at hu
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((newtonRealAxis_value_bound hs Y.logScale θ).trans hu))
  have hStep : dist (Q (P p)) (Q (Y.physicalCircleInput θ))≤
      max (Real.exp D*|p.1.1.2|) |p.1.2.1-Y.criticalHeightParameter| := by
    rw [dist_eq_norm,ep,ec]
    change max ‖Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*p.1.1.2-Y.criticalHeight θ‖
      (max ‖p.1.2.1-Y.criticalHeightParameter‖ ‖p.1.2.2-Y.criticalAngleParameter‖)≤_
    rw [hν,sub_self,norm_zero,max_eq_left (norm_nonneg _),add_sub_cancel_left]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact max_le_max (mul_le_mul_of_nonneg_right hScale (abs_nonneg _)) le_rfl
  exact ((dist_triangle _ _ _).trans (add_le_add hStep hbase)).trans_lt (by linarith only [hWidth])

/-- Whole-band derivative bound, with the output height bounded
by the literal trigonometric reference and the graph error. -/
def frozenBandCubicBudget (A B ε η σ w d : ℝ) : ℝ :=
  let e := 16*A*σ
  let Eg := 32*cubicPartitionBudget*B*w+48*e+6*w*(48*(B+e))^3
  let Q : ℝ := 6*33^3
  let u := 17*d*3
  let N := 3+|ε| *(4/Real.sin 1+(2*|η|+1))+Eg
  let v := (64+16*Q*(1+N)+Q+8*Q^2)*d
  32*cubicPartitionBudget*B*u+48*Eg+6*v*(48*(B+Eg))^3

set_option maxHeartbeats 2500000 in
theorem normalized_frozen_band_cubic_jet_error (δ ε η : ℝ)
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) :
    ∃ A B : ℝ, 1≤A ∧ 1≤B ∧
      ∀ {s α D : ℝ} {x : NewtonLimitState s},
      ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)),
        b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (_hReal : x.Real)
        (_hRoom : dist x (newtonActiveSeed s α)≤D),
        newtonAxisJetFactor 3 s*D≤1/2 → 17*(newtonAxisJetFactor 3 s*D)*3≤1 →
      ∀ (k : ℕ) (R σ w τ : ℝ) (L : PhysicalSheetInput→LiftState),
        b.rOut<R → 0≤σ → 0≤w → w≤1 →
        ContDiffOn ℝ 4 L (physicalLocalCylinder (0,(0,α)) R) →
        (∀ p∈physicalLocalCylinder (0,(0,α)) R, ∀ j : ℕ, j≤4 →
          ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖≤σ) →
      ∀ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
      ∀ μ : ℝ, |μ|≤1 → D+max (Real.exp D*2) |μ-Y.criticalHeightParameter|<b.rIn →
        let Bk := max B (4*(k:ℝ)+1)
        let E := frozenBandCubicBudget A Bk ε η σ w (newtonAxisJetFactor 3 s*D)
        let F := Y.frozenNormalizedLift hs hd _hRoom L S.graph μ
        let F₀ := referenceRealLift k δ Y.criticalAngleParameter ε η μ
        let T := Y.normalizedPhysicalChart hs hd _hRoom L S.graph
        let T₀ := physicalSheetMap (physicalReferenceFamily k δ ε η)
        ∀ p : LiftState, p.2.2∈Icc (-2) 2 → ∀ j : ℕ, j≤3 →
          ‖iteratedFDeriv ℝ j (T-T₀) (barrierFixedInput (μ,Y.criticalAngleParameter) p)‖≤E ∧
          ‖iteratedFDeriv ℝ j (F-F₀) p‖≤E := by
  obtain ⟨A,B,hA,hB,hRefBound,hGraph⟩ := physical_local_slab_cubic_jet_error δ ε η b0
  refine ⟨A,B,hA,hB,fun {s α D x} b hi ho Y hs hd hReal hRoom hsml ha k R σ w τ L hR hσ hw hw₁
    hLC hLoc S μ hμ hWidth => ?_⟩
  dsimp only
  intro z hz j hj
  let Bk := max B (4*(k:ℝ)+1)
  let e := 16*A*σ
  let Eg := 32*cubicPartitionBudget*Bk*w+48*e+6*w*(48*(Bk+e))^3
  let N := 3+|ε| *(4/Real.sin 1+(2*|η|+1))+Eg
  let P := phaseHeightPack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let q := (μ,Y.criticalAngleParameter)
  let p := barrierFixedInput q z
  let U := Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph
  let V := Y.normalizedPhysicalChart hs hd hRoom L S.graph
  have hz₂ : |p.1.1.2|≤2 := abs_le.mpr hz
  have hW : D+max (Real.exp D*|p.1.1.2|) |p.1.2.1-Y.criticalHeightParameter|<b.rIn :=
    (add_le_add (le_refl D) (max_le_max (mul_le_mul_of_nonneg_left hz₂ (Real.exp_nonneg _)) le_rfl)).trans_lt hWidth
  have hpIn : P p∈physicalLocalCylinder (0,(0,α)) b.rIn :=
    Y.packed_input_mem_local_slab hs hd hReal hRoom p rfl hW
  obtain ⟨hF,hE⟩ := hGraph _ b hi ho k R σ w τ L hR hσ hw hw₁ hLC hLoc S
  have hBk : 1≤Bk := hB.trans (le_max_left _ _)
  have hB₀ : 0≤Bk := zero_le_one.trans hBk
  have hA₀ : 0≤A := zero_le_one.trans hA
  have hC : 0≤cubicPartitionBudget := zero_le_one.trans cubicPartitionBudget_one_le
  have hEg₀ : 0≤Eg := by dsimp [Eg,e]; positivity
  have hN₀ : 0≤N := by dsimp only [N]; have := sin_one_pos; positivity
  obtain ⟨hP,hUnpack,_,hJets⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hsml
  have hPA := (hJets p 2 (by norm_num) hz₂ 0 (by decide)).1
  rw [norm_iteratedFDeriv_zero] at hPA
  have hPa : ‖P p-p‖≤1 := hPA.trans (by simpa only [show (1:ℝ)+2=3 by norm_num] using ha)
  have height_le_norm (x : PhysicalSheetInput) : |x.1.1.2|≤‖x‖ := by
    rw [←Real.norm_eq_abs]
    exact ((norm_snd_le _).trans (norm_fst_le _)).trans (norm_fst_le _)
  have hpH : |(P p).1.1.2|≤3 := by
    have hh := (height_le_norm (P p-p)).trans hPa
    change |(P p).1.1.2-p.1.1.2|≤1 at hh
    have he := (abs_sub_abs_le_abs_sub (P p).1.1.2 p.1.1.2).trans hh
    linarith only [he,hz₂]
  have hμP : |(P p).1.2.1|≤1 := hμ
  have hTe := hE (P p) hpIn 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at hTe
  have hOutErr := (height_le_norm (T (P p)-ref (P p))).trans hTe
  change |(T (P p)).1.1.2-(ref (P p)).1.1.2|≤Eg at hOutErr
  have hRefOut := physical_reference_height_abs_le k δ ε η (P p) hpH hμP
  have hOut : |(T (P p)).1.1.2|≤N := by
    have hh := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hOutErr))
    exact hh.trans ((add_le_add (le_refl Eg) hRefOut).trans_eq (by dsimp only [N]; ring))
  have hR₄ : ContDiff ℝ 4 ref := physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 4)
  have hDiff := Y.normalized_physical_chart_cubic_jet_error hs hd hReal hRoom hsml b L S hF
    hBk hEg₀ (by norm_num : (0:ℝ)≤2) hN₀ hR₄ (hRefBound k) p hz₂
    (by simpa only [show (1:ℝ)+2=3 by norm_num] using ha) hpIn hOut (hE _ hpIn) j hj
  refine ⟨?_,?_⟩
  · simpa only [show (1:ℝ)+2=3 by norm_num] using hDiff
  have hUg : U =ᶠ[𝓝 p] V :=
    Y.normalizedPhysicalChart_varyHeight_germ b hs hd hReal hRoom L S.graph S.smooth.continuous p rfl hW
  rw [←((hUg.sub EventuallyEq.rfl).iteratedFDeriv ℝ j).eq_of_nhds] at hDiff
  have hU : ContDiff ℝ 3 U := hUnpack.comp
    ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) S.smooth).comp hP)
  have hTransfer := barrierFixedMap_jet_bound_at (hU.sub (hR₄.of_le (by norm_num))) q z j hj
  have hGerm := Y.frozenNormalizedLift_physicalBand_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η)
    b hs hd hReal hRoom L S.graph S.smooth.continuous μ hWidth z hz
  have hEq : (barrierFixedMap q U-barrierFixedMap q ref) =ᶠ[𝓝 z]
      (Y.frozenNormalizedLift hs hd hRoom L S.graph μ-referenceRealLift k δ Y.criticalAngleParameter ε η μ) :=
    hGerm.sub EventuallyEq.rfl
  have hf := hTransfer.trans hDiff
  change ‖iteratedFDeriv ℝ j (barrierFixedMap q (U-ref)) z‖ ≤ _ at hf
  rw [←barrierFixedMap_sub,((hEq.iteratedFDeriv ℝ j).eq_of_nhds)] at hf
  simpa only [show (1:ℝ)+2=3 by norm_num] using hf

#print axioms packed_input_mem_local_slab
#print axioms normalized_frozen_band_cubic_jet_error

end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end
end BasinCrisis
