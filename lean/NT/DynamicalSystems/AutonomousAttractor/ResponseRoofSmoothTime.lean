import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofSmoothAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

namespace AutonomousStrange.BaseProjective

open Function Filter Set Topology IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof
local notation "M" => RoofClock.RoofSpace (C)
local notation "P" => signedProjection p β i hQ c hRoof
local notation "E" => signedChartInv p β i hQ c hRoof
local notation "I" => (𝓘(ℝ, VT))
local notation "J" => (𝓘(ℝ, ℝ))

theorem signedChart_mem_atlas (z : VT) :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
    (E z).symm ∈ atlas VT M := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
  change (E z).symm ∈ range (fun w => (E w).symm)
  exact ⟨z,rfl⟩

/-- Projection from signed Euclidean coordinates is smooth for the
verified atlas. -/
theorem signedProjection_contMDiff :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
    ContMDiff I I chartSmoothOrder P := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
  letI : IsManifold I chartSmoothOrder M := responseRoof_isManifold p β i hQ c hRoof
  intro z
  have hA : (E z).symm ∈ maximalAtlas I chartSmoothOrder M :=
    subset_maximalAtlas (signedChart_mem_atlas p β i hQ c hRoof z)
  have hz : z∈(E z).symm.target := by
    change z∈Metric.ball z (1/4)
    exact Metric.mem_ball_self (by norm_num)
  exact contMDiffAt_symm_of_mem_maximalAtlas hA hz

theorem contDiff_uncurry_signedTranslate :
    ContDiff ℝ chartSmoothOrder (fun z : ℝ×VT => signedTranslate z.1 z.2) := by
  unfold signedTranslate
  exact contDiff_snd.fst.prodMk (contDiff_snd.snd.add contDiff_fst)

theorem contMDiff_uncurry_signedTranslate :
    ContMDiff ((J).prod I) I chartSmoothOrder (fun z : ℝ×VT => signedTranslate z.1 z.2) := by
  have h₀ : ContMDiff ((J).prod I) I chartSmoothOrder (Prod.snd : ℝ×VT→VT) := contMDiff_snd
  have h₁ : ContMDiff ((J).prod I) J chartSmoothOrder (Prod.fst : ℝ×VT→ℝ) := contMDiff_fst
  have hF : ContMDiff I (𝓘(ℝ,V)) chartSmoothOrder (Prod.fst : VT→V) := contDiff_fst.contMDiff
  have hS : ContMDiff I J chartSmoothOrder (Prod.snd : VT→ℝ) := contDiff_snd.contMDiff
  have hAdd : ContMDiff (𝓘(ℝ, ℝ×ℝ)) J chartSmoothOrder (fun x : ℝ×ℝ => x.1+x.2) :=
    (contDiff_fst.add contDiff_snd).contMDiff
  exact (hF.comp h₀).prodMk_space (hAdd.comp ((hS.comp h₀).prodMk_space h₁))

/-- The whole ℝ-action is jointly smooth on the abstract suspension.
The local expression before normalizing is ordinary height translation,
including where the fundamental strip changes representatives. -/
theorem responseRoof_smooth_time :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
    ContMDiff ((J).prod I) I chartSmoothOrder (uncurry (C).topologicalTime) := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
  letI : IsManifold I chartSmoothOrder M := responseRoof_isManifold p β i hQ c hRoof
  intro z
  obtain ⟨v,hv⟩ := (signedProjection_openQuotient p β i hQ c hRoof).surjective z.2
  let e := (E v).symm
  have hz : z.2∈e.source := by
    change z.2∈P '' Metric.ball v (1/4)
    exact ⟨v,Metric.mem_ball_self (by norm_num),hv⟩
  have heA : e ∈ maximalAtlas I chartSmoothOrder M :=
    subset_maximalAtlas (signedChart_mem_atlas p β i hQ c hRoof v)
  have he : ContMDiffAt I I chartSmoothOrder e z.2 := contMDiffAt_of_mem_maximalAtlas heA hz
  have hCoords : ContMDiffAt ((J).prod I) ((J).prod I) chartSmoothOrder
      (fun w : ℝ×M => (w.1,e w.2)) z :=
    contMDiffAt_fst.prodMk (he.comp z contMDiffAt_snd)
  have hUp : ContMDiffAt ((J).prod I) I chartSmoothOrder
      (fun w : ℝ×M => signedTranslate w.1 (e w.2)) z :=
    contMDiff_uncurry_signedTranslate.contMDiffAt.comp z hCoords
  have hMap : ContMDiffAt ((J).prod I) I chartSmoothOrder
      (fun w : ℝ×M => P (signedTranslate w.1 (e w.2))) z :=
    (signedProjection_contMDiff p β i hQ c hRoof).contMDiffAt.comp z hUp
  apply hMap.congr_of_eventuallyEq
  have hn : ∀ᶠ w : ℝ×M in 𝓝 z, w.2∈e.source :=
    (e.open_source.preimage continuous_snd).mem_nhds hz
  filter_upwards [hn] with w hw
  change (C).topologicalTime w.1 w.2 = P (signedTranslate w.1 (e w.2))
  rw [← signedProjection_time]
  exact congrArg ((C).topologicalTime w.1) (e.left_inv hw).symm

/-- Each complete orbit has the same nonzero vertical velocity in the
signed chart centered at its current point. -/
theorem signed_orbit_vertical_deriv (v : VT) (t : ℝ) :
    HasDerivAt (fun u => (E (signedTranslate t v)).symm
      ((C).topologicalTime u (P v))) ((0:V),1) t := by
  have h : HasDerivAt (fun u => signedTranslate u v) ((0:V),1) t :=
    (hasDerivAt_const t v.1).prodMk ((hasDerivAt_id t).const_add v.2)
  apply h.congr_of_eventuallyEq
  have ht : ∀ᶠ u : ℝ in 𝓝 t, signedTranslate u v∈Metric.ball (signedTranslate t v) (1/4) :=
    h.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  filter_upwards [ht] with u hu
  rw [signedProjection_time]
  let e := E (signedTranslate t v)
  change e.symm (e (signedTranslate u v))=_
  exact e.left_inv hu

#print axioms signedProjection_contMDiff
#print axioms responseRoof_smooth_time
#print axioms signed_orbit_vertical_deriv

end
end AutonomousStrange.BaseProjective
