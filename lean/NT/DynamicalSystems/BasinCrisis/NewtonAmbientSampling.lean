import NT.DynamicalSystems.BasinCrisis.NewtonStripSampling
import NT.DynamicalSystems.BasinCrisis.MovingFrameAmbient

namespace BasinCrisis

open Set Filter Function
open scoped Topology
noncomputable section

def newtonAmbientDeck : NewtonParameterizedState := (newtonTangentUnit,0,0)

/-- The nearby analytic lift on a deck-invariant complex tube.
Deck equivariance is imposed only inside the tube. -/
structure NewtonDeckAmbient where
  G : NewtonParameterizedState → NewtonFrameVec
  tube : Set NewtonParameterizedState
  openTube : IsOpen tube
  analytic : AnalyticOnNhd ℂ G tube
  deckTube : MapsTo (fun x => x+newtonAmbientDeck) tube tube
  deckValue : ∀ x ∈ tube, G (x+newtonAmbientDeck) = G x+newtonTangentUnit

private theorem derivative_of_deck_translation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set NewtonParameterizedState} (hU : IsOpen U)
    {f : NewtonParameterizedState → E} (hf : DifferentiableOn ℂ f U)
    {d : E} (hmap : MapsTo (fun x => x+newtonAmbientDeck) U U)
    (heq : ∀ x ∈ U, f (x+newtonAmbientDeck)=f x+d)
    {x : NewtonParameterizedState} (hx : x ∈ U) :
    fderiv ℂ f (x+newtonAmbientDeck) = fderiv ℂ f x := by
  have h1 := (hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have h2 := (hf.differentiableAt (hU.mem_nhds (hmap hx))).hasFDerivAt
  have hId : HasFDerivAt (fun y : NewtonParameterizedState => y+newtonAmbientDeck)
      (ContinuousLinearMap.id ℂ NewtonParameterizedState) x := by
    simpa only [id_eq] using (hasFDerivAt_id x).add_const newtonAmbientDeck
  have hs : HasFDerivAt (fun y => f (y+newtonAmbientDeck)) (fderiv ℂ f (x+newtonAmbientDeck)) x := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using h2.comp x hId
  have hh : (fun y => f (y+newtonAmbientDeck)) =ᶠ[𝓝 x] (fun y => f y+d) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq y hy
  exact (hs.congr_of_eventuallyEq hh.symm).unique (h1.add_const d)

namespace NewtonDeckAmbient

def first (A : NewtonDeckAmbient) :
    NewtonParameterizedState → NewtonParameterizedState →L[ℂ] NewtonFrameVec := fderiv ℂ A.G

def second (A : NewtonDeckAmbient) :
    NewtonParameterizedState → NewtonParameterizedState →L[ℂ] (NewtonParameterizedState →L[ℂ] NewtonFrameVec) :=
  fderiv ℂ A.first

theorem first_analytic (A : NewtonDeckAmbient) : AnalyticOnNhd ℂ A.first A.tube := A.analytic.fderiv

theorem second_analytic (A : NewtonDeckAmbient) : AnalyticOnNhd ℂ A.second A.tube := A.first_analytic.fderiv

theorem first_deck (A : NewtonDeckAmbient) {x : NewtonParameterizedState} (hx : x ∈ A.tube) :
    A.first (x+newtonAmbientDeck) = A.first x :=
  derivative_of_deck_translation A.openTube A.analytic.differentiableOn A.deckTube A.deckValue hx

theorem second_deck (A : NewtonDeckAmbient) {x : NewtonParameterizedState} (hx : x ∈ A.tube) :
    A.second (x+newtonAmbientDeck) = A.second x :=
  derivative_of_deck_translation A.openTube A.first_analytic.differentiableOn A.deckTube
    (fun _ hy => (A.first_deck hy).trans (add_zero _).symm) hx

end NewtonDeckAmbient

def newtonLiftPath {R : ℝ} (k : NewtonAnalyticVector R) (μ ν : ℂ) (z : ℂ) : NewtonParameterizedState :=
  (newtonLiftEmbedding k z,μ,ν)

theorem newtonLiftPath_differentiable {R : ℝ} (k : NewtonAnalyticVector R) (μ ν : ℂ) :
    DifferentiableOn ℂ (newtonLiftPath k μ ν) (fourierStrip R) :=
  (newtonLiftEmbedding_differentiable k).prodMk (differentiableOn_const (c := (μ,ν)))

theorem newtonLiftPath_deck {R : ℝ} (k : NewtonAnalyticVector R) (μ ν : ℂ) (z : ℂ) :
    newtonLiftPath k μ ν (z+1) = newtonLiftPath k μ ν z+newtonAmbientDeck := by
  unfold newtonLiftPath newtonAmbientDeck
  rw [newtonLiftEmbedding_deck]
  change (_,μ,ν) = (_,μ+0,ν+0)
  simp

def newtonLiteralConjugacyDefect {R : ℝ}
    (A : NewtonDeckAmbient) (k : NewtonAnalyticVector R) (μ ν : ℂ) (α : ℝ) (z : ℂ) : NewtonFrameVec :=
  A.G (newtonLiftPath k μ ν z) - newtonLiftEmbedding k (z+(α:ℂ))

theorem newtonLiteralConjugacyDefect_data {R : ℝ}
    (A : NewtonDeckAmbient) (k : NewtonAnalyticVector R) (μ ν : ℂ) (α : ℝ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    {C : ℝ} (hC : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect A k μ ν α z‖ ≤ C) :
    NewtonStripSample R (newtonLiteralConjugacyDefect A k μ ν α) C := by
  refine ⟨?_,?_ ,hC⟩
  · exact (A.analytic.differentiableOn.comp (newtonLiftPath_differentiable k μ ν) hpath).sub
      ((newtonLiftEmbedding_differentiable k).comp (by fun_prop) (fun z hz => strip_real_add_mem hz α))
  · intro z hz
    unfold newtonLiteralConjugacyDefect
    rw [newtonLiftPath_deck,A.deckValue _ (hpath hz),
      show z+1+(α:ℂ)=z+(α:ℂ)+1 by ring,newtonLiftEmbedding_deck]
    abel

/-- Sample a literal first derivative column along the lifted
embedding. The period is derived by differentiating the ambient
deck equation, not postulated for the column. -/
theorem newtonFirstColumn_data {R : ℝ} (A : NewtonDeckAmbient)
    (k : NewtonAnalyticVector R) (μ ν : ℂ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    (v : NewtonParameterizedState) {C : ℝ}
    (hD : ∀ z ∈ fourierStrip R, ‖A.first (newtonLiftPath k μ ν z)‖ ≤ C) :
    NewtonStripSample R (fun z => A.first (newtonLiftPath k μ ν z) v) (C*‖v‖) := by
  refine ⟨(A.first_analytic.differentiableOn.comp
    (newtonLiftPath_differentiable k μ ν) hpath).clm_apply (differentiableOn_const v),?_,?_⟩
  · intro z hz
    rw [newtonLiftPath_deck,A.first_deck (hpath hz)]
  · intro z hz
    exact ((A.first _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD z hz) (norm_nonneg _))

theorem newtonSecondColumn_data {R : ℝ} (A : NewtonDeckAmbient)
    (k : NewtonAnalyticVector R) (μ ν : ℂ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    (v w : NewtonParameterizedState) {C : ℝ}
    (hD : ∀ z ∈ fourierStrip R, ‖A.second (newtonLiftPath k μ ν z)‖ ≤ C) :
    NewtonStripSample R (fun z => A.second (newtonLiftPath k μ ν z) v w) (C*‖v‖*‖w‖) := by
  refine ⟨((A.second_analytic.differentiableOn.comp
    (newtonLiftPath_differentiable k μ ν) hpath).clm_apply (differentiableOn_const v)).clm_apply
      (differentiableOn_const w),?_,?_⟩
  · intro z hz
    rw [newtonLiftPath_deck,A.second_deck (hpath hz)]
  · intro z hz
    have hh := ((A.second _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD z hz) (norm_nonneg _))
    exact (((A.second _) v).le_opNorm w).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

/-- The actual five column inputs for the ambient log prediction are
available on an admissible analytic strip. -/
def newtonSampleHessianTable {R : ℝ} (A : NewtonDeckAmbient)
    (k : NewtonAnalyticVector R) (μ ν : ℂ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    (w : NewtonParameterizedState) {C : ℝ}
    (hD : ∀ z ∈ fourierStrip R, ‖A.second (newtonLiftPath k μ ν z)‖ ≤ C) :
    NewtonAmbientColumnTable R :=
  ⟨newtonSampleVector (newtonSecondColumn_data A k μ ν hpath (newtonTangentUnit,0,0) w hD),
    newtonSampleVector (newtonSecondColumn_data A k μ ν hpath (newtonFastUnit,0,0) w hD),
    newtonSampleVector (newtonSecondColumn_data A k μ ν hpath (newtonSlowUnit,0,0) w hD),
    newtonSampleVector (newtonSecondColumn_data A k μ ν hpath (0,1,0) w hD),
    newtonSampleVector (newtonSecondColumn_data A k μ ν hpath (0,0,1) w hD)⟩

theorem newtonSampleHessianTable_eval {R : ℝ} (A : NewtonDeckAmbient)
    (k : NewtonAnalyticVector R) (μ ν : ℂ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube)
    (w : NewtonParameterizedState) {C : ℝ}
    (hD : ∀ z ∈ fourierStrip R, ‖A.second (newtonLiftPath k μ ν z)‖ ≤ C) (z : fourierStrip R) :
    let T := newtonSampleHessianTable A k μ ν hpath w hD
    let J := A.second (newtonLiftPath k μ ν z)
    newtonVectorEval T.statePhase z = J (newtonTangentUnit,0,0) w ∧
    newtonVectorEval T.stateFast z = J (newtonFastUnit,0,0) w ∧
    newtonVectorEval T.stateSlow z = J (newtonSlowUnit,0,0) w ∧
    newtonVectorEval T.height z = J (0,1,0) w ∧
    newtonVectorEval T.angle z = J (0,0,1) w := by
  simp only [newtonSampleHessianTable,newtonSampleVector_eval,and_self]

#print axioms NewtonDeckAmbient.first_deck
#print axioms NewtonDeckAmbient.second_deck
#print axioms newtonLiteralConjugacyDefect_data
#print axioms newtonFirstColumn_data
#print axioms newtonSampleHessianTable_eval

end
end BasinCrisis
