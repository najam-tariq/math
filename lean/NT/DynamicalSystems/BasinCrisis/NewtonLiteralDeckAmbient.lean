import NT.DynamicalSystems.BasinCrisis.NewtonAmbientSampling
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralReference

namespace BasinCrisis

open Set
noncomputable section

private theorem analytic_sin_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : X → ℂ} {x : X} (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => Complex.sin (g y)) x :=
  (Complex.analyticOnNhd_sin (s:=univ) _ (mem_univ _)).comp hg

private theorem analytic_cos_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : X → ℂ} {x : X} (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => Complex.cos (g y)) x :=
  (Complex.analyticOnNhd_cos (s:=univ) _ (mem_univ _)).comp hg

private theorem analytic_const_mul_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : X → ℂ} {x : X} (hg : AnalyticAt ℂ g x) (c : ℂ) :
    AnalyticAt ℂ (fun y => c*g y) x := (analyticAt_const (v:=c)).mul hg

theorem complexLiteralReference_analytic (L δ ε η : ℝ) :
    AnalyticOnNhd ℂ (complexLiteralReference L δ ε η) univ := by
  intro x _
  let t : NewtonParameterizedState → ℂ := fun u => u.1.1
  let f : NewtonParameterizedState → ℂ := fun u => u.1.2.1
  let z : NewtonParameterizedState → ℂ := fun u => u.1.2.2
  let μ : NewtonParameterizedState → ℂ := fun u => u.2.1
  let ν : NewtonParameterizedState → ℂ := fun u => u.2.2
  let c : ℂ := 2*(Real.pi:ℂ)
  have ht : AnalyticAt ℂ t x := ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))).analyticAt x
  have hf : AnalyticAt ℂ f x := (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))).analyticAt x
  have hz : AnalyticAt ℂ z x := (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))).analyticAt x
  have hμ : AnalyticAt ℂ μ x := ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ))).analyticAt x
  have hν : AnalyticAt ℂ ν x := ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ))).analyticAt x
  have hw : AnalyticAt ℂ (fun u => complexReferenceRadial (z u)) x := by
    unfold complexReferenceRadial
    exact analytic_const_mul_coord (((analyticAt_const (v := (1:ℂ))).sub (analytic_cos_comp hz)).mul
      (analytic_sin_comp (hz.add (analyticAt_const (v := (1:ℂ)))))) _
  have hsc := (analytic_sin_comp (analytic_const_mul_coord hf c)).mul
    (analytic_sin_comp (analytic_const_mul_coord ht c))
  have hcc := (analytic_sin_comp (analytic_const_mul_coord hf (2*c))).mul
    (analytic_cos_comp (analytic_const_mul_coord ht c))
  have hPhase := (ht.add hν).add (analytic_const_mul_coord (hsc.add hcc) ((δ:ℂ)/c))
  have hforce := (analytic_const_mul_coord ((analyticAt_const (v:=(1:ℂ))).sub
    (analytic_cos_comp (analytic_const_mul_coord hf c))) (η:ℂ)).sub hμ
  have hSlow := (hz.sub (analytic_const_mul_coord hw (ε:ℂ))).add (analytic_const_mul_coord hforce (ε:ℂ))
  exact hPhase.prod ((analytic_const_mul_coord hf (L:ℂ)).prod hSlow)

theorem complexLiteralReference_deck (L δ ε η : ℝ) (u : NewtonParameterizedState) :
    complexLiteralReference L δ ε η (u+newtonAmbientDeck) =
      complexLiteralReference L δ ε η u+newtonTangentUnit := by
  unfold complexLiteralReference
  simp only [newtonAmbientDeck,newtonTangentUnit,Prod.fst_add,Prod.snd_add,add_zero]
  rw [show 2*(Real.pi:ℂ)*(u.1.1+1) = 2*(Real.pi:ℂ)*u.1.1+2*(Real.pi:ℂ) by ring,
    Complex.sin_add_two_pi, Complex.cos_add_two_pi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add,Prod.snd_add,add_zero] <;> ring

/-- The actual complexified archived reference is a deck-equivariant
analytic lift on any deck-invariant open tube. -/
def literalReferenceDeckAmbient (L δ ε η : ℝ) (tube : Set NewtonParameterizedState)
    (hOpen : IsOpen tube) (hDeck : MapsTo (fun x => x+newtonAmbientDeck) tube tube) :
    NewtonDeckAmbient :=
  ⟨complexLiteralReference L δ ε η,tube,hOpen,(complexLiteralReference_analytic L δ ε η).mono (subset_univ _),
    hDeck,fun x _ => complexLiteralReference_deck L δ ε η x⟩

/-- Add a periodic analytic perturbation to the same actual
deck-equivariant family, without requiring its extension outside the
complex tube. -/
def NewtonDeckAmbient.addPeriodic (A : NewtonDeckAmbient) (g : NewtonParameterizedState → NewtonFrameVec)
    (hg : AnalyticOnNhd ℂ g A.tube) (hPer : ∀ x ∈ A.tube, g (x+newtonAmbientDeck)=g x) :
    NewtonDeckAmbient where
  G x := A.G x+g x
  tube := A.tube
  openTube := A.openTube
  analytic := A.analytic.add hg
  deckTube := A.deckTube
  deckValue x hx := by
    rw [A.deckValue x hx,hPer x hx]
    abel

theorem NewtonDeckAmbient.addPeriodic_first (A : NewtonDeckAmbient) (g : NewtonParameterizedState → NewtonFrameVec)
    (hg : AnalyticOnNhd ℂ g A.tube) (hPer : ∀ x ∈ A.tube, g (x+newtonAmbientDeck)=g x)
    {x : NewtonParameterizedState} (hx : x ∈ A.tube) :
    (A.addPeriodic g hg hPer).first x - A.first x = fderiv ℂ g x := by
  have hA := (A.analytic x hx).differentiableAt.hasFDerivAt
  have hG := (hg x hx).differentiableAt.hasFDerivAt
  change fderiv ℂ (A.G+g) x - fderiv ℂ A.G x = fderiv ℂ g x
  rw [(hA.add hG).fderiv,add_sub_cancel_left]

#print axioms complexLiteralReference_analytic
#print axioms complexLiteralReference_deck
#print axioms NewtonDeckAmbient.addPeriodic_first

end
end BasinCrisis
