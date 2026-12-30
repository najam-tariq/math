import NT.DynamicalSystems.BasinCrisis.NewtonLimitColumnReads
import NT.DynamicalSystems.BasinCrisis.NewtonStageLimitConjugacy

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem NewtonLiteralStage.actual_limit_column_reads
    {A : NewtonDeckAmbient} {s w α L E t : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L E hw i) (ht : t ≤ s) (hs : s ≤ newtonFiveWork s w i 0) :
    NewtonLimitColumnReads A α ht (newtonActiveRestrict hs X.view) (X.old.raw.restrict (ht.trans hs)) := by
  let hi := ht.trans hs
  let V := newtonActiveRestrict hs X.view
  refine ⟨fun z => rfl,?_,?_⟩
  · intro z
    have he := X.path.sampleFirst_eval (newtonMeasuredActive_lt s hw i).le ambientFastDirection
      (stripInclusion hi z)
    change newtonVectorEval (X.old.raw.restrict hi).fast z = _ at he
    have hp := X.trace_at_limit_width hs (stripInclusion ht z)
    change V.tracePath (stripInclusion ht z) =
      newtonLiftPath X.path.k X.path.μ X.path.ν (stripInclusion hi z) at hp
    rw [← hp,X.map_eq] at he
    exact he
  · intro z
    have he := X.path.sampleFirst_eval (newtonMeasuredActive_lt s hw i).le ambientSlowDirection
      (stripInclusion hi z)
    change newtonVectorEval (X.old.raw.restrict hi).slow z = _ at he
    have hp := X.trace_at_limit_width hs (stripInclusion ht z)
    change V.tracePath (stripInclusion ht z) =
      newtonLiftPath X.path.k X.path.μ X.path.ν (stripInclusion hi z) at hp
    rw [← hp,X.map_eq] at he
    exact he

theorem NewtonLimitState.AnalyticRead.actual_limit_column_reads
    {s t a α r C D : ℝ} {A : NewtonDeckAmbient} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (jets : NewtonUniformSeedJets A a α r C)
    (hs : s ≤ a) (hd : D ≤ r) (hD : dist x (newtonActiveSeed s α) ≤ D) (ht : t < s) :
    let I := Y.admitted jets hs hd hD
    NewtonLimitColumnReads A α ht.le x (newtonSampledColumns I ht α) := by
  let I := Y.admitted jets hs hd hD
  refine ⟨?_,?_,?_⟩
  · intro z
    have hy := Y.tangent (stripTranslation s α (stripInclusion ht.le z))
    exact (newtonSampledColumns_tangent I ht α z).unique hy
  · intro z
    have he := I.sampleFirst_eval ht.le ambientFastDirection z
    have hp := Y.admitted_tracePath jets hs hd hD (stripInclusion ht.le z)
    change (newtonLiftPath I.k I.μ I.ν z) = x.tracePath (stripInclusion ht.le z) at hp
    rw [hp] at he
    exact he
  · intro z
    have he := I.sampleFirst_eval ht.le ambientSlowDirection z
    have hp := Y.admitted_tracePath jets hs hd hD (stripInclusion ht.le z)
    change (newtonLiftPath I.k I.μ I.ν z) = x.tracePath (stripInclusion ht.le z) at hp
    rw [hp] at he
    exact he

#print axioms NewtonLiteralStage.actual_limit_column_reads
#print axioms NewtonLimitState.AnalyticRead.actual_limit_column_reads

end
end CoupledNewtonData
end BasinCrisis
