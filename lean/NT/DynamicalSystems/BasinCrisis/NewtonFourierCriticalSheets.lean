import NT.DynamicalSystems.BasinCrisis.NewtonFourierRestoredFamily
import NT.DynamicalSystems.BasinCrisis.NewtonGaugeLocalSlabHeight

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section

/-- The actual cutoff sheet and its corrected critical circle for
one seed angle in a coefficient slice. All graph and chart fields
refer to that same Fourier lift and state. -/
structure FourierCriticalSheetRead
    (A : NewtonDeckAmbient) (L : PhysicalSheetInput→LiftState)
    (k : ℕ) (δ ε η α t D w τ ξ : ℝ) (ht : 0 < t) (hd : D < 1)
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) (ν : ℝ) where
  bump : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)
  inner_radius : bump.rIn=b0.rIn
  outer_radius : bump.rOut=b0.rOut
  room : D < bump.rIn
  sheet : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η bump L) w τ
  sheet_periodic : ∀ z, sheet.graph (z+physicalSheetPhaseDeck)=sheet.graph z
  sheet_maps_into : ∀ z, let p : PhysicalSheetInput := (z,sheet.graph z)
    physicalSheetSlabProjection p ∈ Metric.closedBall (0,(0,α)) bump.rIn →
      (physicalSheetMap L p).2=sheet.graph (physicalSheetMap L p).1
  captures : ∀ (p : ℕ→PhysicalSheetInput) C,
    (∀ n, p (n+1)=physicalSheetMap L (p n)) →
    (∀ n, physicalSheetSlabProjection (p n)∈Metric.closedBall (0,(0,α)) bump.rIn) →
    (∀ n, |(p n).2|≤C) → ∀ n, (p n).2=sheet.graph (p n).1
  cutoff_smooth : ContDiff ℝ 4 (physicalSlabLocalLift k δ ε η bump L)
  cutoff_horizontal : ∀ p (j : ℕ), j≤4 →
    ‖iteratedFDeriv ℝ j (physicalSheetHorizontalResidual k (physicalSlabLocalLift k δ ε η bump L)) p‖≤ξ
  cutoff_center : ∀ p (j : ℕ), j≤4 →
    ‖iteratedFDeriv ℝ j (physicalSheetForwardCenter (physicalSlabLocalLift k δ ε η bump L)-
      physicalReferenceCenter δ ε η) p‖≤ξ
  state : NewtonLimitState t
  read : state.AnalyticRead
  is_real : state.Real
  near_seed : dist state (newtonActiveSeed t α)≤D
  physical_angle : read.criticalAngleParameter=ν
  in_tube : ∀ z : fourierStrip t, state.tracePath z∈A.tube
  orbit : ∀ z : fourierStrip t, A.G (state.tracePath z)=state.traceLift ((z:ℂ)+(α:ℂ))
  on_sheet : ∀ θ, (read.physicalCircleInput θ).2=sheet.graph (read.physicalCircleInput θ).1
  unit_height : ∀ θ : ℝ, HasDerivAt (fun v : ℝ =>
    (read.normalizedPhysicalChart ht hd near_seed L sheet.graph
      (((θ,v),(state.2.2.2.1.re,state.2.2.2.2.re)),0)).1.1.2) 1 0

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 3800000 in
/-- The common sheet and the unit normalized height derivative are
realized by the original Fourier maps, on compact positive-measure
sets of physical angles. The movement allowance is chosen after a
uniform gauge bound and the sheet budgets, before the coefficient ball. -/
theorem open_fourier_family_with_critical_sheets
    (modes : ι→NewtonFourierMode)
    {δ ε η a W s t w τ K R : ℝ}
    {n : ℕ} {hw : 0 < w}
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (hε : 0 < ε) (haW : a < W) (ht₀ : 0 < t) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n)
    (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) (hR : b0.rOut < R) :
    ∃ k₀ : ℕ, 1≤k₀ ∧ ∀ k≥k₀, ∀ lo hi : ℝ, lo < hi →
      ∀ target σ₀ w₀ τ₀ ξ : ℝ,
      0 < target → 0 < σ₀ → 0 < w₀ → w₀≤1 → 0 < τ₀ → τ₀≤1 → 0 < ξ →
      ∃ (D : ℝ) (_ : 0 < D) (hd : D < 1), D≤target ∧ D < b0.rIn ∧
      ∃ γ > 0, ∃ U : Set (ι→ℝ), IsOpen U ∧ 0∈U ∧ ∀ c∈U,
        let A := FourierCoefficientAmbient k δ ε η modes c
        let L := FourierCoefficientLift k δ ε η modes c
        ContDiff ℝ 4 L ∧
        (∀ p, ∀ j : ℕ, j≤4 → ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖≤σ₀) ∧
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
        (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
        ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
          ∀ ν∈V, ∃ α∈Ioo lo hi ∩ diophantineAngles γ τ,
            Nonempty (FourierCriticalSheetRead A L k δ ε η α t D w₀ τ₀ ξ ht₀ hd b0 ν) := by
  obtain ⟨kSheet,As,hAs,hSheet⟩ := physical_smooth_sheet_from_local_slab δ ε η b0
  obtain ⟨Ac,hAc,hCut⟩ := physicalSlabLocalLift_jet_bounds_uniform b0
  let k₀ := max 1 kSheet
  refine ⟨k₀,le_max_left _ _,fun k hk lo hi hab target σ₀ w₀ τ₀ ξ hTarget hσ₀ hw₀ hw₁ hτ₀ hτ₁ hξ => ?_⟩
  have hk₁ : 1 ≤ k := (le_max_left _ _).trans hk
  have hkS : kSheet ≤ k := (le_max_right _ _).trans hk
  let m : ℝ := 4*(k:ℝ)+1
  have hm : 1 < m := by
    dsimp [m]
    exact_mod_cast (show 1 < 4*k+1 by omega)
  have hm3 : 3 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 3 ≤ 4*k+1 by omega)
  let P : Set ℝ := Icc (lo-1) (hi+1)
  obtain ⟨J,hJ,hRestore⟩ := uniform_gauge_trace_shift hm δ s (isCompact_Icc (a:=lo-1) (b:=hi+1))
  obtain ⟨M,hM,hFact⟩ := uniform_gauge_slow_phase_factor hm δ s (isCompact_Icc (a:=lo-1) (b:=hi+1))
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  let Q := K^50*(1+J)
  have hQ : 0 < Q := mul_pos (pow_pos (by linarith only [hK]) _) (by linarith only [hJ])
  let H := max Q (1+3*M*Q)
  have hH : 0 < H := hQ.trans_le (le_max_left _ _)
  let D' := min target (min (1/4) (b0.rIn/2))
  have hD' : 0 < D' := lt_min hTarget (lt_min (by norm_num) (half_pos b0.rIn_pos))
  have hdQ : D'≤1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : D'<1 := hdQ.trans_lt (by norm_num)
  have hdR : D'<b0.rIn := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self b0.rIn_pos)
  let Dmax := min 1 (min (D'/H) (1/(4*M*Q)))
  have hDmax : 0 < Dmax := lt_min zero_lt_one (lt_min (div_pos hD' hH) (by positivity))
  let σ := min σ₀ (min ((min w₀ τ₀)/(16*As)) (ξ/(16*Ac)))
  have hσ : 0 < σ := lt_min hσ₀
    (lt_min (div_pos (lt_min hw₀ hτ₀) (by linarith only [hAs]))
      (div_pos hξ (by linarith only [hAc])))
  have hσS : 16*As*σ ≤ min w₀ τ₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith only [hAs] : 0 < 16*As)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  have hσC : 16*Ac*σ ≤ ξ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith only [hAc] : 0 < 16*Ac)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨G,U,hU,hU₀,l,u,γ,ρ,D,hl,hlu,hu,hγ,hρ,hD,hmax,hFamily⟩ :=
    open_fourier_family_with_physical_angles (δ:=δ) (η:=η) (hw:=hw) modes k hk₁
      hε hab haW (ht₀.trans ht) ht hsw hOuter hτ hn hDmax hσ
  have hD₁ : D≤1 := hmax.trans (min_le_left _ _)
  have hHD : H*D≤D' := by
    rw [mul_comm]
    exact (le_div_iff₀ hH).mp (hmax.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hQD : Q*D≤D' :=
    (mul_le_mul_of_nonneg_right (show Q≤H from le_max_left _ _) hD.le).trans hHD
  have hσD : 2*M*(Q*D)≤1/2 := by
    have hh : D*(4*M*Q)≤1 := (le_div_iff₀ (by positivity : 0 < 4*M*Q)).mp
      (hmax.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh]
  have hCost : D+ (3/2)*(2*M*(Q*D))≤D' := by
    calc
      _ = (1+3*M*Q)*D := by ring
      _ ≤ H*D := mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le
      _ ≤ D' := hHD
  refine ⟨D',hD',hd₁,min_le_left _ _,hdR,γ,hγ,U,hU,hU₀,fun c hc => ?_⟩
  obtain ⟨hL,hJets,hPhase,hFast,F,hFc,hFpos,hRead⟩ := hFamily c hc
  refine ⟨hL,fun p j hj => (hJets p j hj).trans (min_le_left _ _),hPhase,hFast,
    F.physicalAngle '' (Icc l u ∩ diophantineAngles γ τ),hFc,hFpos,?_⟩
  rintro _ ⟨α,hα,rfl⟩
  have hαlo : lo < α := hl.trans_le hα.1.1
  have hαhi : α < hi := hα.1.2.trans_lt hu
  refine ⟨α,⟨⟨hαlo,hαhi⟩,hα.2⟩,?_⟩
  let A := FourierCoefficientAmbient k δ ε η modes c
  let L := FourierCoefficientLift k δ ε η modes c
  let B := G.transport A
  let x := (F.traces α hα).limit
  let p₀ : PhysicalSheetSlabCoordinates := (0,(0,α))
  let b : ContDiffBump p₀ := ⟨b0.rIn,b0.rOut,b0.rIn_pos,b0.rIn_lt_rOut⟩
  obtain ⟨S,hPeriodic,hInto,hCaptures⟩ := hSheet p₀ b rfl rfl R hR k hkS L w₀ τ₀ σ
    hw₀ hw₁ hτ₀.le hτ₁ hσ.le (hσS.trans (min_le_left _ _)) (hσS.trans (min_le_right _ _))
    hL.contDiffOn (fun p _ j hj => hJets p j hj) (fun p _ => hPhase p)
  obtain ⟨hF,hHoriz,hCenter⟩ := hCut p₀ b rfl rfl k δ ε η R σ L hR hσ.le
    hL.contDiffOn (fun p _ j hj => hJets p j hj)
  obtain ⟨⟨r,C,σ₁,σ₂,tube,hGeo⟩,_⟩ := hRead α hα
  obtain ⟨Y,hReal,_,_,hOrbit,hy,hn',hRealF,hzero,_⟩ := hGeo
  have hsA : s ≤ a := (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
  have hRoom : dist x (newtonActiveSeed s α) ≤ D := (F.traces α hα).room
  have hν := (Y.critical_parameter_seed_error hRoom).2
  have hP : Y.criticalAngleParameter∈P := by
    change lo-1 ≤ Y.criticalAngleParameter ∧ Y.criticalAngleParameter ≤ hi+1
    exact ⟨by linarith only [hαlo,hD₁,(abs_le.mp hν).1],
      by linarith only [hαhi,hD₁,(abs_le.mp hν).2]⟩
  have hTube (z : fourierStrip s) : x.tracePath z∈B.tube :=
    x.tracePath_mem_tube tube.jets hsA tube.room hRoom z
  have hSource (z : ℂ) (hz : z∈fourierStrip s) : x.tracePath z∈G.source :=
    (hTube ⟨z,hz⟩).1
  obtain ⟨y,Z,hyR,hyNear,_,hyParam,hyTrace⟩ :=
    restored_analytic_read_from_gauge_bound Y G ht hK hGap hReal hRoom
      (mul_nonneg hJ hD.le) hSource (hRestore Y hReal hP hRoom hD₁)
  have hNear : dist y (newtonActiveSeed t α)≤Q*D :=
    hyNear.trans_eq (by dsimp only [Q]; ring)
  have hScale : ‖(newtonRestrict ht.le Y.logScale).val‖≤D := by
    have hh := (newtonActive_dist_components hRoom).2.2.1
    change ‖x.2.2.1-0‖≤D at hh
    rw [sub_zero,←Y.scale] at hh
    exact (stripRestrict_norm_le ht.le Y.logScale.val).trans hh
  have hBudget : max (Q*D) (‖(newtonRestrict ht.le Y.logScale).val‖+(3/2)*(2*M*(Q*D)))≤D' :=
    max_le hQD ((add_le_add hScale le_rfl).trans hCost)
  let I := Y.admitted tube.jets hsA tube.room hRoom
  let N := (newtonSampledColumns I ht α).solveSlowFrame α hy hm3 hn'
  have hN : ‖N.P.val‖≤1 := N.small.trans (by norm_num)
  have hNFactor := hFact Y ht.le hReal hP (hRoom.trans hD₁) hN
  have hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p∈A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p)) := fun _ _ => rfl
  obtain ⟨u',hR',hRoom',hTube',hOrbit',hGraph',hUnit⟩ :=
    restored_gauge_local_slab_unit_height G Y Z tube.jets hsA tube.room hRoom ht₀ ht hm3
      hReal hyR hTube hOrbit hyTrace hSame hNear (hQD.trans (hdQ.trans (by norm_num))) hMpos.le
      hσD hBudget b hd₁ hdR S (hF.of_le (by norm_num)) hτ₀.le hy hn' hRealF hzero hNFactor
  have hAngle : (Z.withLogScale u').criticalAngleParameter=F.physicalAngle α := by
    rw [F.physicalAngle_eq hα]
    exact congrArg (fun q : ℂ × ℂ => q.2.re) hyParam
  exact ⟨⟨b,rfl,rfl,hdR,S,hPeriodic,hInto,hCaptures,hF,
    fun p j hj => (hHoriz p j hj).trans hσC, fun p j hj => (hCenter p j hj).trans hσC,
    y.withLogScale u',Z.withLogScale u',hR',hRoom',hAngle,hTube',hOrbit',hGraph',hUnit⟩⟩

#print axioms open_fourier_family_with_critical_sheets

end
end CoupledNewtonData
end BasinCrisis
