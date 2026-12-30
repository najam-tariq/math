import NT.DynamicalSystems.BasinCrisis.NewtonLiteralScaledLimit
import Mathlib.Analysis.Complex.RealDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Set
noncomputable section

/-- Phase coordinate of the reconstructed limit on the real axis. -/
def NewtonLimitState.AnalyticRead.realPhase {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (θ : ℝ) : ℝ :=
  (newtonLiftEmbedding Y.k (θ:ℂ)).1.re

private theorem realPhase_hasDeriv {s : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (hs : 0 < s) (θ : ℝ) :
    HasDerivAt Y.realPhase ((x.2.1 (stripRealPoint hs θ)).1.re) θ := by
  let P := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let z := stripRealPoint hs θ
  have hd := (P.hasFDerivAt.comp_hasDerivAt (z:ℂ) (Y.tangent z)).real_of_complex
  exact hd

theorem NewtonLimitState.AnalyticRead.realPhase_deck {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (θ : ℝ) : Y.realPhase (θ+1) = Y.realPhase θ + 1 := by
  unfold NewtonLimitState.AnalyticRead.realPhase
  rw [Complex.ofReal_add,Complex.ofReal_one,newtonLiftEmbedding_deck]
  simp [newtonTangentUnit,Prod.fst_add,Complex.add_re]

/-- The small real limit is globally a graph over its phase.
The derivative is bounded below by the tracked tangent budget, and
the bounded periodic displacement makes the phase map onto. -/
theorem NewtonLimitState.AnalyticRead.realPhase_bijective {s α D : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) :
    StrictMono Y.realPhase ∧ Function.Surjective Y.realPhase := by
  obtain ⟨hk,ht,_,_,_⟩ := newtonActive_dist_components hRoom
  change ‖x.1-0‖ ≤ D at hk
  change ‖x.2.1-BoundedContinuousFunction.const (fourierStrip s) newtonTangentUnit‖ ≤ D at ht
  rw [sub_zero] at hk
  have hD₀ := (norm_nonneg _).trans hk
  have hphase : ∀ θ, |Y.realPhase θ-θ| ≤ D := by
    intro θ
    let z := stripRealPoint hs θ
    have he := Y.lift (θ:ℂ) z.property
    unfold NewtonLimitState.AnalyticRead.realPhase
    rw [he]
    unfold NewtonLimitState.traceLift newtonTraceExtend
    have hz : (θ:ℂ) ∈ fourierStrip s := z.property
    rw [dif_pos hz]
    change |(newtonReferenceCircle (θ:ℂ)+x.1 z).1.re-θ| ≤ D
    have hh : (newtonReferenceCircle (θ:ℂ)+x.1 z).1.re-θ = (x.1 z).1.re := by
      simp only [newtonReferenceCircle,Prod.fst_add,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
    rw [hh]
    exact (Complex.abs_re_le_norm _).trans ((le_max_left _ _).trans ((x.1.norm_coe_le_norm z).trans hk))
  have hTan (θ : ℝ) : 1-D ≤ (x.2.1 (stripRealPoint hs θ)).1.re := by
    let z := stripRealPoint hs θ
    have e : ‖(x.2.1 z).1-1‖ ≤ D :=
      (le_max_left _ _).trans
        (((x.2.1-BoundedContinuousFunction.const (fourierStrip s) newtonTangentUnit).norm_coe_le_norm z).trans ht)
    have h := (Complex.abs_re_le_norm ((x.2.1 z).1-1)).trans e
    rw [Complex.sub_re,Complex.one_re] at h
    exact by linarith [(abs_le.mp h).1]
  have hm : StrictMono Y.realPhase := by
    apply strictMono_of_deriv_pos
    intro θ
    rw [(realPhase_hasDeriv Y hs θ).deriv]
    exact (sub_pos.mpr hD).trans_le (hTan θ)
  refine ⟨hm,?_⟩
  intro y
  let l := y-D-1
  let r := y+D+1
  have hcont : Continuous Y.realPhase :=
    continuous_iff_continuousAt.mpr fun θ => (realPhase_hasDeriv Y hs θ).continuousAt
  have hl := (abs_le.mp (hphase l)).2
  have hr := (abs_le.mp (hphase r)).1
  have he : y ∈ Icc (Y.realPhase l) (Y.realPhase r) := by
    dsimp only [l,r] at hl hr
    exact ⟨by linarith,by linarith⟩
  obtain ⟨θ,_,hθ⟩ := intermediate_value_Icc (show l ≤ r by dsimp [l,r]; linarith) hcont.continuousOn he
  exact ⟨θ,hθ⟩

#print axioms NewtonLimitState.AnalyticRead.realPhase_bijective
#print axioms NewtonLimitState.AnalyticRead.realPhase_deck

end
end CoupledNewtonData
end BasinCrisis
