import NT.DynamicalSystems.BasinCrisis.PhysicalSmoothZeroSheet
import NT.DynamicalSystems.BasinCrisis.NewtonRealPhaseChart
import NT.DynamicalSystems.BasinCrisis.NewtonAngleFamilyLimitGeometry

namespace BasinCrisis

open scoped BoundedContinuousFunction

noncomputable section

/-- Shift the physical phase lift by one turn, without shifting
height, horizontal lift, or the parameters. -/
def physicalSheetPhaseDeck : PhysicalSheetCenter :=
  ((1,0),(0,0))

theorem PhysicalSmoothZeroSheet.phase_periodic {L : PhysicalSheetInput→LiftState}
    {w τ : ℝ} (s : PhysicalSmoothZeroSheet L w τ)
    (hDeck : ∀ p, physicalSheetMap L (p+(physicalSheetPhaseDeck,0)) =
      physicalSheetMap L p+(physicalSheetPhaseDeck,0)) (z : PhysicalSheetCenter) :
    s.graph (z+physicalSheetPhaseDeck)=s.graph z := by
  let a (n : ℕ) := ((physicalSheetMap L)^[n]) (z,s.graph z)
  have ha (n : ℕ) : a (n+1)=physicalSheetMap L (a n) :=
    Function.iterate_succ_apply' _ _ _
  have haG (n : ℕ) : (a n).2=s.graph (a n).1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ha]
      have he : a n = ((a n).1,s.graph (a n).1) := Prod.ext rfl ih
      conv_lhs => rw [he]
      conv_rhs => rw [he]
      exact s.invariant (a n).1
  let p (n : ℕ) := a n+(physicalSheetPhaseDeck,0)
  have hp (n : ℕ) : p (n+1)=physicalSheetMap L (p n) := by
    change a (n+1)+(physicalSheetPhaseDeck,0)=physicalSheetMap L (a n+(physicalSheetPhaseDeck,0))
    rw [ha,hDeck]
  have hB (n : ℕ) : |(p n).2| ≤ w := by
    change |(a n).2+0| ≤ w
    rw [add_zero,haG]
    simpa only [sub_zero] using s.small.1 (a n).1
  have h := s.captures p w hp hB 0
  change s.graph z+0=s.graph (z+physicalSheetPhaseDeck) at h
  simpa only [add_zero] using h.symm

namespace CoupledNewtonData

/-- Read an ambient output in physical order, rather than the
internal phase-first order of the Newton equations. -/
def physicalReadNewton (p : NewtonFrameVec) : LiftState :=
  (p.2.1.re,p.1.re,p.2.2.re)

def physicalInputNewton (p : PhysicalSheetInput) : NewtonParameterizedState :=
  (((p.1.1.1:ℂ),(p.2:ℂ),(p.1.1.2:ℂ)),(p.1.2.1:ℂ),(p.1.2.2:ℂ))

def NewtonLimitState.AnalyticRead.physicalCircle {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (θ : ℝ) : LiftState :=
  physicalReadNewton (newtonLiftEmbedding Y.k (θ:ℂ))

private theorem ofReal_re_of_conj_eq {z : ℂ} (h : star z=z) : (z.re:ℂ)=z := by
  have hz : z.im=0 := Complex.conj_eq_iff_im.mp h
  apply Complex.ext <;> simp [hz]

/-- The physical circle state carries its actual passive parameters. -/
def NewtonLimitState.AnalyticRead.physicalCircleInput {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (θ : ℝ) : PhysicalSheetInput :=
  physicalSheetPack (Y.physicalCircle θ) (x.2.2.2.1.re,x.2.2.2.2.re)

theorem NewtonLimitState.AnalyticRead.physicalCircleInput_eq_trace
    {s : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead) (hs : 0 < s)
    (hReal : x.Real) (t : ℝ) :
    physicalInputNewton (Y.physicalCircleInput t) = x.tracePath (stripRealPoint hs t) := by
  have hKr := Y.embedding_real hReal
  let p := newtonLiftEmbedding Y.k (t:ℂ)
  have hp : p=star p := by
    simpa only [Complex.conj_ofReal] using newtonLiftEmbedding_star hKr (t:ℂ)
  have he₁ : star p.1=p.1 := (congrArg Prod.fst hp).symm
  have he₂ : star p.2.1=p.2.1 := (congrArg (fun q : NewtonFrameVec => q.2.1) hp).symm
  have he₃ : star p.2.2=p.2.2 := (congrArg (fun q : NewtonFrameVec => q.2.2) hp).symm
  have hLift := Y.lift (t:ℂ) (stripRealPoint hs t).property
  change (((p.1.re:ℂ),(p.2.1.re:ℂ),(p.2.2.re:ℂ)),(x.2.2.2.1.re:ℂ),(x.2.2.2.2.re:ℂ)) =
    (x.traceLift (t:ℂ),x.2.2.2.1,x.2.2.2.2)
  rw [ofReal_re_of_conj_eq he₁,ofReal_re_of_conj_eq he₂,ofReal_re_of_conj_eq he₃,
    ofReal_re_of_conj_eq hReal.2.2.2.1,ofReal_re_of_conj_eq hReal.2.2.2.2]
  exact congrArg (fun v : NewtonFrameVec => (v,x.2.2.2.1,x.2.2.2.2)) hLift

theorem NewtonLimitState.AnalyticRead.physicalCircle_step
    {s α : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} (hs : 0 < s)
    (hReal : x.Real)
    (hTube : ∀ z : fourierStrip s, x.tracePath z ∈ A.tube)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p))) (t : ℝ) :
    L (Y.physicalCircleInput t) = Y.physicalCircle (t+α) := by
  have hEq := Y.physicalCircleInput_eq_trace hs hReal t
  rw [hSame _ (by rw [hEq]; exact hTube _),hEq,hConj]
  change physicalReadNewton (x.traceLift ((t:ℂ)+(α:ℂ))) =
    physicalReadNewton (newtonLiftEmbedding Y.k ((t+α:ℝ):ℂ))
  have hm : ((t+α:ℝ):ℂ) ∈ fourierStrip s := (stripRealPoint hs (t+α)).property
  rw [← Complex.ofReal_add,Y.lift _ hm]

theorem NewtonLimitState.AnalyticRead.physicalCircle_step_full
    {s α : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} (hs : 0 < s)
    (hReal : x.Real)
    (hTube : ∀ z : fourierStrip s, x.tracePath z ∈ A.tube)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p))) (t : ℝ) :
    physicalSheetMap L (Y.physicalCircleInput t) = Y.physicalCircleInput (t+α) := by
  have h := Y.physicalCircle_step hs hReal hTube hConj hSame t
  change (((L (Y.physicalCircleInput t)).2,_),(L (Y.physicalCircleInput t)).1) = _
  rw [h]
  rfl

/-- The two models use the same orbit when their lifts agree on the
real part of the ambient tube. The measured horizontal coordinate is
bounded by the displacement norm; the angular lift can be unbounded. -/
theorem NewtonLimitState.AnalyticRead.on_physical_sheet
    {s α w τ : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} (hs : 0 < s)
    (hReal : x.Real) (S : PhysicalSmoothZeroSheet L w τ)
    (hTube : ∀ z : fourierStrip s, x.tracePath z ∈ A.tube)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p))) (θ : ℝ) :
    (Y.physicalCircle θ).1 = S.graph ((Y.physicalCircle θ).2,(x.2.2.2.1.re,x.2.2.2.2.re)) := by
  let params := (x.2.2.2.1.re,x.2.2.2.2.re)
  have hOrbit (t : ℝ) : L (physicalSheetPack (Y.physicalCircle t) params) = Y.physicalCircle (t+α) :=
    Y.physicalCircle_step hs hReal hTube hConj hSame t
  have hBound (t : ℝ) : |(Y.physicalCircle t).1| ≤ ‖Y.k.2.1.val‖ := by
    have hmem : (t:ℂ) ∈ fourierStrip s := (stripRealPoint hs t).property
    change |(stripExtend Y.k.2.1.val (t:ℂ)).re| ≤ _
    rw [stripExtend_apply _ hmem]
    exact (Complex.abs_re_le_norm _).trans (Y.k.2.1.val.norm_coe_le_norm _)
  exact S.contains_rotating_circle Y.physicalCircle params α _ hOrbit hBound θ

#print axioms PhysicalSmoothZeroSheet.phase_periodic
#print axioms NewtonLimitState.AnalyticRead.physicalCircleInput_eq_trace
#print axioms NewtonLimitState.AnalyticRead.physicalCircle_step_full
#print axioms NewtonLimitState.AnalyticRead.on_physical_sheet

end CoupledNewtonData

end
end BasinCrisis
