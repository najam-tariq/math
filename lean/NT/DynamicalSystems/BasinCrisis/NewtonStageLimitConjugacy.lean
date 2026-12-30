import NT.DynamicalSystems.BasinCrisis.NewtonRealizedLiteralStage
import NT.DynamicalSystems.BasinCrisis.NewtonTraceConjugacyLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Metric
open scoped Topology
noncomputable section

/-- On the limiting strip an active observation is the literal
physical path of its realized stage. -/
theorem NewtonLiteralStage.trace_at_limit_width
    {A : NewtonDeckAmbient} {s w α L E t : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L E hw i) (ht : t ≤ newtonFiveWork s w i 0)
    (z : fourierStrip t) :
    (newtonActiveRestrict ht X.view).tracePath z = newtonLiftPath X.path.k X.path.μ X.path.ν z := by
  unfold NewtonLiteralStage.view
  rw [newtonActiveSample_restrict]
  exact newtonActiveSample_tracePath _ _ _ _ _ z

/-- A realized mesh limit satisfies the actual lifted conjugacy
equation of its ambient map. The tube claim is provided by the same
seed balls that controlled the iterates. -/
theorem literal_stage_limit_conjugacy
    {A : NewtonDeckAmbient} {s w α L a r C D : ℝ} {hw : 0 < w}
    (jets : NewtonUniformSeedJets A a α r C) (hs : s ≤ a) (hd : D ≤ r)
    {E : ℕ → ℝ} {x : ∀ i, NewtonLiteralStage A s w α L (E i) hw i}
    {xLim : NewtonLimitState s}
    (hE : Tendsto E atTop (𝓝 0))
    (hlim : Tendsto (fun i => newtonActiveRestrict
        (newtonWorkWidth_above_fixed (s:=s) (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le (x i).view)
      atTop (𝓝 xLim))
    (hRoom : dist xLim (newtonActiveSeed s α) ≤ D) :
    ∀ z : fourierStrip s, A.G (xLim.tracePath z) = xLim.traceLift ((z:ℂ)+(α:ℂ)) := by
  apply NewtonLimitState.trace_limit_conjugacy hlim hE
    (NewtonLimitState.tracePath_mem_tube jets hs hd hRoom)
  intro n z
  let hl := (newtonWorkWidth_above_fixed (s:=s) (m:=5) (i:=0) (n:=n) hw (by decide) (by decide)).le
  let v := newtonActiveRestrict hl (x n).view
  let I := (x n).path
  let w' := stripTranslation s α z
  have hp : v.tracePath z = newtonLiftPath I.k I.μ I.ν z := (x n).trace_at_limit_width hl z
  have hshift : v.traceLift ((z:ℂ)+(α:ℂ)) = newtonLiftEmbedding I.k ((z:ℂ)+(α:ℂ)) :=
    congrArg Prod.fst ((x n).trace_at_limit_width hl w')
  change ‖A.G (v.tracePath z)-v.traceLift ((z:ℂ)+(α:ℂ))‖ ≤ E n
  rw [hp,hshift,← (x n).map_eq]
  have hz : (z:ℂ) ∈ fourierStrip (newtonMeasuredOuter s w n) :=
    lt_of_lt_of_le z.property (hl.trans (newtonMeasuredActive_lt s hw n).le)
  exact ((x n).conjugacy z hz).trans (by
    have hE₀ := (norm_nonneg _).trans ((x n).conjugacy z hz)
    linarith)

#print axioms literal_stage_limit_conjugacy

end
end CoupledNewtonData
end BasinCrisis
