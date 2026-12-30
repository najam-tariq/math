import NT.DynamicalSystems.BasinCrisis.NewtonLimitPhaseGraph

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set
open scoped Topology

noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- The real-axis lift in the order phase, expanding coordinate,
height. Taking real components is exact for a real limit. -/
def realAxisLift (Y : x.AnalyticRead) (θ : ℝ) : ℝ × ℝ × ℝ :=
  let p := newtonLiftEmbedding Y.k (θ:ℂ)
  (p.1.re,p.2.1.re,p.2.2.re)

theorem realAxisLift_continuous (Y : x.AnalyticRead) (hs : 0 < s) :
    Continuous Y.realAxisLift := by
  have hp : Continuous (fun θ : ℝ => newtonLiftEmbedding Y.k (θ:ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have h := newtonLiftEmbedding_hasDerivAt (half_lt_self hs) Y.k (stripRealPoint (half_pos hs) θ)
    have h' : ContinuousAt (newtonLiftEmbedding Y.k) (θ:ℂ) := h.continuousAt
    have hc : ContinuousAt Complex.ofReal θ := Complex.continuous_ofReal.continuousAt
    exact h'.comp hc
  exact (Complex.continuous_re.comp hp.fst).prodMk
    ((Complex.continuous_re.comp hp.snd.fst).prodMk (Complex.continuous_re.comp hp.snd.snd))

theorem realAxisLift_deck (Y : x.AnalyticRead) (θ : ℝ) :
    Y.realAxisLift (θ+1) = Y.realAxisLift θ+(1,0,0) := by
  unfold realAxisLift
  rw [Complex.ofReal_add,Complex.ofReal_one,newtonLiftEmbedding_deck]
  simp [newtonTangentUnit,Prod.mk_add_mk,Complex.add_re]

/-- The real phase projection gives an order-preserving
homeomorphism of the lift. -/
def phaseHomeomorph (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) : ℝ ≃ₜ ℝ :=
  let h := Y.realPhase_bijective hs hD hRoom
  (h.1.orderIsoOfSurjective Y.realPhase h.2).toHomeomorph

theorem phaseHomeomorph_apply (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (θ : ℝ) :
    Y.phaseHomeomorph hs hD hRoom θ = Y.realPhase θ := rfl

/-- Straighten the real circle itself by its phase graph. This
construction does not assert invariance of a transverse surface. -/
def circleStraightening (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := by
  let p := Y.phaseHomeomorph hs hD hRoom
  let g := Y.realAxisLift
  have hg : Continuous g := Y.realAxisLift_continuous hs
  refine
    { toFun := fun u => (p u.1,(g u.1).2.1+u.2.1,(g u.1).2.2+u.2.2)
      invFun := fun u => let θ := p.symm u.1
        (θ,u.2.1-(g θ).2.1,u.2.2-(g θ).2.2)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro ⟨a,b,c⟩
    simp only [p.symm_apply_apply,add_sub_cancel_left]
  · rintro ⟨a,b,c⟩
    simp only [p.apply_symm_apply,add_sub_cancel]
  · exact (p.continuous.comp continuous_fst).prodMk
      (((hg.snd.fst.comp continuous_fst).add continuous_snd.fst).prodMk
        ((hg.snd.snd.comp continuous_fst).add continuous_snd.snd))
  · have hp := p.symm.continuous.comp (continuous_fst : Continuous (fun u : ℝ × ℝ × ℝ => u.1))
    exact hp.prodMk
      ((continuous_snd.fst.sub (hg.snd.fst.comp hp)).prodMk
        (continuous_snd.snd.sub (hg.snd.snd.comp hp)))

theorem circleStraightening_axis (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (θ : ℝ) :
    Y.circleStraightening hs hD hRoom (θ,0,0) = Y.realAxisLift θ := by
  change (Y.realPhase θ,(Y.realAxisLift θ).2.1+0,(Y.realAxisLift θ).2.2+0) = _
  simp only [add_zero]
  rfl

theorem circleStraightening_deck (Y : x.AnalyticRead) (hs : 0 < s) (hD : D < 1)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (θ u v : ℝ) :
    Y.circleStraightening hs hD hRoom (θ+1,u,v) =
      Y.circleStraightening hs hD hRoom (θ,u,v)+(1,0,0) := by
  let g := Y.realAxisLift
  change (Y.realPhase (θ+1),(g (θ+1)).2.1+u,(g (θ+1)).2.2+v) =
    (Y.realPhase θ,(g θ).2.1+u,(g θ).2.2+v)+(1,0,0)
  rw [Y.realPhase_deck,show g (θ+1)=g θ+(1,0,0) from Y.realAxisLift_deck θ]
  simp [Prod.mk_add_mk]

end
end NewtonLimitState.AnalyticRead

#print axioms NewtonLimitState.AnalyticRead.circleStraightening
#print axioms NewtonLimitState.AnalyticRead.circleStraightening_deck

end CoupledNewtonData
end BasinCrisis
