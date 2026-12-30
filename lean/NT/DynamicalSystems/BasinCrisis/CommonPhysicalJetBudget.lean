import NT.DynamicalSystems.BasinCrisis.FrozenBandCubicBounds
import NT.DynamicalSystems.BasinCrisis.ActualBarrierBudgetFromLocalJets

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

theorem frozenBandCubicBudget_small (A B ε η target : ℝ) (hTarget : 0<target) :
    ∃ t>0, t ≤ 1/51 ∧ ∀ σ w d : ℝ, σ∈Icc 0 t → w∈Icc 0 t → d∈Icc 0 t →
      frozenBandCubicBudget A B ε η σ w d ≤ target := by
  let f (x : ℝ×ℝ×ℝ) := frozenBandCubicBudget A B ε η x.1 x.2.1 x.2.2
  have hf : Continuous f := by unfold f frozenBandCubicBudget; fun_prop
  have h0 : f (0,0,0)=0 := by simp [f,frozenBandCubicBudget]
  obtain ⟨a,ha,hClose⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (x := (0,0,0))) target hTarget
  let t := min (a/2) (1/51)
  have ht : 0<t := lt_min (half_pos ha) (by norm_num)
  refine ⟨t,ht,min_le_right _ _,fun σ w d hσ hw hd => ?_⟩
  have hDist : dist ((σ,w,d):ℝ×ℝ×ℝ) (0,0,0)<a := by
    change max (dist σ 0) (max (dist w 0) (dist d 0))<a
    simp only [Real.dist_eq,sub_zero,abs_of_nonneg hσ.1,abs_of_nonneg hw.1,abs_of_nonneg hd.1]
    have hta : t<a := (min_le_left _ _).trans_lt (half_lt_self ha)
    exact max_lt (hσ.2.trans_lt hta) (max_lt (hw.2.trans_lt hta) (hd.2.trans_lt hta))
  have h := hClose hDist
  rw [h0,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans h.le

set_option maxHeartbeats 2500000 in
/-- The axis and the full physical band use one perturbation
budget, chosen before the continued angle, height, lift, and
graph. The band estimate covers derivatives with respect to
both passive parameters as well as the frozen lifted dynamics.
A fixed angular and height reference costs only the parameter
shift at order zero. -/
theorem actual_common_cubic_barrier_and_band
    (δ ε η : ℝ) (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (slope near : ℝ) (hSlope : 0<slope) (hNear : 0<near) (k : ℕ) (hk : 1 ≤ k) :
    ∃ t>0, ∀ {s α D : ℝ} {x : NewtonLimitState s},
      ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)),
        b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (_hReal : x.Real)
        (_hRoom : dist x (newtonActiveSeed s α) ≤ D),
        newtonAxisJetFactor 3 s*D ≤ t → D<b.rIn →
      ∀ (R σ w τ : ℝ) (L : PhysicalSheetInput→LiftState),
        b.rOut<R → σ∈Icc 0 t → w∈Icc 0 t →
        ContDiffOn ℝ 4 L (physicalLocalCylinder (0,(0,α)) R) →
        (∀ p∈physicalLocalCylinder (0,(0,α)) R, ∀ j : ℕ, j ≤ 4 →
          ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) →
        (∀ p∈physicalLocalCylinder (0,(0,α)) R, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
      ∀ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
        (∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z) →
        (∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1) →
        (∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) →
        let G := Y.normalizedBarrierMap hs hd _hRoom L S.graph
        (∀ θ, HasDerivAt (fun y : ℝ => (G (0,θ,y)).2.2) 1 0) →
        (∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
          (∀ θ, movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ) ∧
          (∀ θ, ‖l θ‖ ≤ slope) ∧ (∀ θ, ‖deriv l θ‖ ≤ slope) ∧
          (∀ θ, ‖deriv (deriv l) θ‖ ≤ slope) ∧
          ∀ θ, shiftedFeedbackHeight G (movingBarrierGraph l) 0 θ 0=0 ∧
            HasDerivAt (fun z => shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0) 0 0) ∧
        ∀ μ : ℝ, |μ| ≤ 1 → D+max (Real.exp D*2) |μ-Y.criticalHeightParameter|<b.rIn →
        let F := Y.frozenNormalizedLift hs hd _hRoom L S.graph μ
        let T := Y.normalizedPhysicalChart hs hd _hRoom L S.graph
        let T₀ := physicalSheetMap (physicalReferenceFamily k δ ε η)
        ∀ p : LiftState, p.2.2∈Icc (-2) 2 → ∀ j : ℕ, j ≤ 3 →
          ‖iteratedFDeriv ℝ j (T-T₀) (barrierFixedInput (μ,Y.criticalAngleParameter) p)‖ ≤ near/2 ∧
          ∀ ν₀ μ₀, max |Y.criticalAngleParameter-ν₀| |ε*(μ₀-μ)| ≤ near/2 →
            ‖iteratedFDeriv ℝ j (F-referenceRealLift k δ ν₀ ε η μ₀) p‖ ≤ near := by
  obtain ⟨t₁,h1,hBarrier⟩ := actual_moving_barrier_threshold_from_local_jets δ ε η b0 slope hSlope k hk
  obtain ⟨A,B,_,_,hBand⟩ := normalized_frozen_band_cubic_jet_error δ ε η b0
  let Bk := max B (4*(k:ℝ)+1)
  obtain ⟨t₂,h2,h2₁,hSize⟩ := frozenBandCubicBudget_small A Bk ε η (near/2) (half_pos hNear)
  let t := min t₁ t₂
  have ht₁ : t ≤ t₁ := min_le_left _ _
  have ht₂ : t ≤ t₂ := min_le_right _ _
  refine ⟨t,lt_min h1 h2,fun {s α D x} b hi ho Y hs hd hReal hRoom hCost hdb R σ w τ L hR hσ hw hLC hLoc
    hDeck S hgDeck hS hK => ?_⟩
  dsimp only
  intro hUnit
  have hCost₂ := hCost.trans ht₂
  have hw₂ : w∈Icc 0 t₂ := ⟨hw.1,hw.2.trans ht₂⟩
  have hσ₂ : σ∈Icc 0 t₂ := ⟨hσ.1,hσ.2.trans ht₂⟩
  have hd₀ : 0 ≤ D := dist_nonneg.trans hRoom
  have hc₀ : 0 ≤ newtonAxisJetFactor 3 s*D :=
    mul_nonneg (zero_le_one.trans (newtonAxisJetFactor_one_le 3 s)) hd₀
  have hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2 :=
    (hCost₂.trans h2₁).trans (by norm_num)
  have ha : 17*(newtonAxisJetFactor 3 s*D)*3 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCost₂.trans h2₁)
      (by norm_num : (0:ℝ) ≤ 17)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by norm_num)
  have hE := hSize σ w (newtonAxisJetFactor 3 s*D) hσ₂ hw₂ ⟨hc₀,hCost₂⟩
  refine ⟨hBarrier b hi ho Y hs hd hReal hRoom (hCost.trans ht₁) hdb R σ w τ L hR
    ⟨hσ.1,hσ.2.trans ht₁⟩ ⟨hw.1,hw.2.trans ht₁⟩ hLC hLoc hDeck S hgDeck hS hK hUnit,?_⟩
  intro μ hμ hWidth p hp j hj
  let F := Y.frozenNormalizedLift hs hd hRoom L S.graph μ
  obtain ⟨hT,hF⟩ := hBand b hi ho Y hs hd hReal hRoom hSmall ha k R σ w τ L hR hσ.1 hw.1
    ((hw₂.2.trans h2₁).trans (by norm_num)) hLC hLoc S μ hμ hWidth p hp j hj
  refine ⟨hT.trans hE,fun ν₀ μ₀ hShift => ?_⟩
  obtain ⟨_,_,hLift₄⟩ := physicalSlabLocalLift_jet_bounds_uniform b0
  obtain ⟨hFC,_,_⟩ := hLift₄ _ b hi ho k δ ε η R σ L hR hσ.1 hLC hLoc
  have hGerm := Y.frozenNormalizedLift_physicalBand_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η)
    b hs hd hReal hRoom L S.graph S.smooth.continuous μ hWidth p hp
  have hFAt : ContDiffAt ℝ j F p := by
    have hh := Y.frozenNormalizedLift_contDiff hs hd hReal hRoom hSmall
      (hFC.of_le (by norm_num)) S.smooth μ
    exact ((hh.of_le (by exact_mod_cast hj)).contDiffAt).congr_of_eventuallyEq hGerm.symm
  exact (frozen_reference_jet_error_shift (ν₀:=ν₀) (μ₀:=μ₀) hFAt (hF.trans hE)).trans
    ((add_le_add le_rfl hShift).trans_eq (by ring))

#print axioms frozenBandCubicBudget_small
#print axioms actual_common_cubic_barrier_and_band

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
