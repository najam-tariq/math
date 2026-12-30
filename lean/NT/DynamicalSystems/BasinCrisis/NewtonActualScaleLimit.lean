import NT.DynamicalSystems.BasinCrisis.NewtonActualLimitColumns
import NT.DynamicalSystems.BasinCrisis.NewtonNormalBlockLimit
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralTubeData

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Metric
open scoped Topology
noncomputable section

private theorem stripRestrict_tendsto {s t : ℝ} (ht : t ≤ s)
    {f : ℕ → StripFunction s} {v : StripFunction s} (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n => stripRestrict ht (f n)) atTop (𝓝 (stripRestrict ht v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  rw [dist_eq_norm] at hn ⊢
  rw [← map_sub]
  exact (stripRestrict_norm_le ht _).trans_lt hn

private theorem restricted_stage_scale_small {A : NewtonDeckAmbient} {s w α L E t : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L E hw i) (ht : t ≤ newtonFiveWork s w i 0) :
    ‖(newtonSampleScaleDefect (X.old.slowFrame.restrict ht) (newtonRestrict ht X.old.scaleLog)).val‖ ≤ E := by
  rw [← newtonSampleScaleDefect_restrict]
  exact (newtonRestrict_val_norm_le ht _).trans X.height

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3500 in
/-- On any strictly smaller limit strip the actual normalized slow
frame of the analytic limit has zero log-scale residual. This uses
the normal blocks of the actual realized stages, not auxiliary
blocks chosen at the limit. -/
theorem literal_stage_limit_scale
    {A : NewtonDeckAmbient} {s w α L a δ ε r C D σ σ₂ ρ t : ℝ} {hw : 0 < w}
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D) (hs : s ≤ a) (hL : 3 ≤ L) (ht : t < s)
    {E : ℕ → ℝ} (x : ∀ i, NewtonLiteralStage A s w α L (E i) hw i)
    {xLim : NewtonLimitState s} (Y : xLim.AnalyticRead)
    (hE : Tendsto E atTop (𝓝 0))
    (hlim : Tendsto (fun i => newtonActiveRestrict
        (newtonWorkWidth_above_fixed (s:=s) (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le (x i).view)
      atTop (𝓝 xLim))
    (hRoom : dist xLim (newtonActiveSeed s α) ≤ D)
    (hEach : ∀ i, dist (x i).view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ D) :
    let I := Y.admitted tube.jets hs tube.room hRoom
    let Z := newtonSampledColumns I ht α
    ∃ (hy : ∀ z, (1/2:ℝ) ≤ ‖Z.tangent.1.val z‖)
      (hnear : NearStripNormal t (Z.normal hy).stripValues L),
      newtonSampleScaleDefect (Z.solveSlowFrame α hy hL hnear) (newtonRestrict ht.le Y.logScale) = 0 := by
  let I := Y.admitted tube.jets hs tube.room hRoom
  let Z := newtonSampledColumns I ht α
  let v := newtonRestrict ht.le Y.logScale
  let hs₀ (i : ℕ) : s ≤ newtonFiveWork s w i 0 :=
    (newtonWorkWidth_above_fixed (s:=s) (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le
  let t₀ (i : ℕ) := ht.le.trans (hs₀ i)
  let trace (i : ℕ) := newtonActiveRestrict (hs₀ i) (x i).view
  let Xi (i : ℕ) := (x i).old.raw.restrict (t₀ i)
  have hI : I.ambient = A := rfl
  have hTube : NewtonSeedTubeBounds I.ambient a α L δ ε r C σ := hI.symm ▸ tube.jets.seedTube tube.first
  have hAt : dist (newtonActiveSample ht I.k v I.μ I.ν) (newtonActiveSeed t α) ≤ D := by
    have h' := newtonActiveRestrict_dist_le ht.le xLim (newtonActiveSeed s α)
    rw [newtonActiveSeed_restrict] at h'
    exact ((Y.restrict_observation ht).symm ▸ h').trans hRoom
  have hnear := (NewtonLiteralFrameNeighborhood.of_active_distance (I:=I) (h:=ht) hTube
    (ht.le.trans hs) tube.room tube.frameRoom tube.radius_nonneg tube.radius_small tube.jetRoom v hAt tube.shear).1
  let hy := hnear.tangentLower
  let hn := hnear.normal_near hy
  let G := Z.solveSlowFrame α hy hL hn
  let F (i : ℕ) := (x i).old.slowFrame.restrict (t₀ i)
  let xiTan (i : ℕ) (z : fourierStrip t) : (1/2:ℝ) ≤ ‖(Xi i).tangent.1.val z‖ :=
    (x i).old.tangentLower (stripInclusion (t₀ i) z)
  have hRead (i : ℕ) : NewtonLimitColumnReads A α ht.le (trace i) (Xi i) :=
    (x i).actual_limit_column_reads ht.le (hs₀ i)
  have hReadY : NewtonLimitColumnReads A α ht.le xLim Z :=
    Y.actual_limit_column_reads tube.jets hs tube.room hRoom ht
  have hRoom' (i : ℕ) : dist (trace i) (newtonActiveSeed s α) ≤ D := by
    have h := newtonActiveRestrict_dist_le (hs₀ i) (x i).view
      (newtonActiveSeed (newtonFiveWork s w i 0) α)
    rw [newtonActiveSeed_restrict] at h
    exact h.trans (hEach i)
  have ⟨hTan,hFast,hSlow⟩ := NewtonLimitColumnReads.tendsto tube.jets hs tube.room hRead hReadY hlim hRoom' hRoom
  obtain ⟨hl,hb,hc,ha⟩ := NewtonSampledColumns.normal_tendsto Xi Z xiTan hy hTan hFast hSlow
  have hN (i : ℕ) : (Xi i).normal (xiTan i) = (F i).N :=
    (x i).old.raw.normal_restrict (t₀ i) (x i).old.tangentLower
  have hL₀ (i : ℕ) : (F i).L = G.L := (x i).degree
  let u (i : ℕ) := newtonRestrict (t₀ i) (x i).old.scaleLog
  have hu : Tendsto (fun i => (u i).val) atTop (𝓝 v.val) := by
    have hObs := (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
    have hRes := stripRestrict_tendsto ht.le hObs
    have hv : v.val = stripRestrict ht.le xLim.2.2.1 :=
      congrArg (stripRestrict ht.le) Y.scale
    rw [hv]
    exact hRes
  have hDef : Tendsto (fun i => (newtonSampleScaleDefect (F i) (u i)).val) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hE ε hε] with i hi
    have hBound := restricted_stage_scale_small (x i) (t₀ i)
    rw [dist_zero_right] at hi ⊢
    exact hBound.trans_lt ((le_abs_self (E i)).trans_lt hi)
  exact ⟨hy,hn,sampleScaleDefect_limit_zero F G u v hL₀
    (by simpa only [hN] using hl) (by simpa only [hN] using hb)
    (by simpa only [hN] using hc) (by simpa only [hN] using ha) hu hDef⟩

#print axioms literal_stage_limit_scale

end
end CoupledNewtonData
end BasinCrisis
