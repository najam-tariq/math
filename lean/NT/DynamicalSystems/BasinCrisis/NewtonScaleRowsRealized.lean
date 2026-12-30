import NT.DynamicalSystems.BasinCrisis.NewtonUniformScale
import NT.DynamicalSystems.BasinCrisis.NewtonLogRestriction

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The exact logarithmic Newton row, written on the smallest
strip. The normal increment and slope response here are the same
as those used in predicting the updated multiplier. -/
theorem newton_scale_response_pointwise {s α : ℝ}
    (W : NewtonScaleData s α) (F : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) (d η : NewtonAnalytic s)
    (hN : F.N.stripValues = W.oldNormal) (hP : F.P.val = W.P)
    (hH : newtonIncrementBlock H = W.predictedNormal)
    (hV : (F.slopeResponse H).val = W.V) (hη : η.val = W.η)
    (hnear : NearStripNormal s W.oldNormal W.L) (hsmall : ‖W.P‖ ≤ 1/4)
    (hGraph : SlowGraphEquation α W.oldNormal W.P)
    (hd : d.val = stripSlowLog (slowBaseN W.oldNormal W.P)
        (fun z => (slow_graph_triangularization W.hL hnear hsmall hGraph z).2.1) +
      W.h - stripShift α W.h)
    (hsolve : newtonCohomology s α η + F.logBlockResponse H = -d) :
    SlowLinearEquation α W.oldNormal W.predictedNormal W.P W.V ∧
      d.val + (W.η - stripShift α W.η) +
        stripSlowLogVariation (slowBaseN W.oldNormal W.P)
          (slowMultiplierLinearVariation W.oldNormal W.predictedNormal W.P W.V)
          (fun z => (slow_graph_triangularization W.hL hnear hsmall hGraph z).2.1) = 0 := by
  have hV' := F.slopeResponse_equation H
  rw [hN,hP,hH,hV] at hV'
  refine ⟨hV',?_⟩
  have hresp : (F.logBlockResponse H).val =
      stripSlowLogVariation (slowBaseN W.oldNormal W.P)
        (slowMultiplierLinearVariation W.oldNormal W.predictedNormal W.P W.V)
        (fun z => (slow_graph_triangularization W.hL hnear hsmall hGraph z).2.1) := by
    rw [F.logBlockResponse_apply]
    ext z
    rw [stripSlowLogVariation_apply,stripSlowLogVariation_apply]
    have hn : F.nSlow.val z = slowBaseN W.oldNormal W.P z := by
      change slowBaseN F.N.stripValues F.P.val z = _
      rw [hN,hP]
    rw [hn,hN,hH,hP,hV]
  rw [← hresp,← hη]
  exact newton_scale_row_cancellation d (F.logBlockResponse H) η hsolve

/-- Restrict the old log response in the solved fourth row before
using the exact scale cancellation. Neither a smaller-strip
response nor an independent slope solve is substituted. -/
theorem newton_scale_response_restricted {R s α : ℝ} (hs : s ≤ R)
    (W : NewtonScaleData s α) (F : NewtonSlowOperatorFrame R α)
    (H : NewtonBlockIncrement R) (d : NewtonAnalytic R) (η : NewtonAnalytic s)
    (hN : (F.restrict hs).N.stripValues = W.oldNormal) (hP : (F.restrict hs).P.val = W.P)
    (hH : newtonIncrementBlock (newtonBlockIncrementRestrict hs H) = W.predictedNormal)
    (hV : (newtonRestrict hs (F.slopeResponse H)).val = W.V) (hη : η.val = W.η)
    (hnear : NearStripNormal s W.oldNormal W.L) (hsmall : ‖W.P‖ ≤ 1/4)
    (hGraph : SlowGraphEquation α W.oldNormal W.P)
    (hd : (newtonRestrict hs d).val = stripSlowLog (slowBaseN W.oldNormal W.P)
        (fun z => (slow_graph_triangularization W.hL hnear hsmall hGraph z).2.1) +
      W.h - stripShift α W.h)
    (hsolve : newtonCohomology s α η + newtonRestrict hs (F.logBlockResponse H) =
      newtonRestrict hs (-d)) :
    SlowLinearEquation α W.oldNormal W.predictedNormal W.P W.V ∧
      (newtonRestrict hs d).val + (W.η - stripShift α W.η) +
        stripSlowLogVariation (slowBaseN W.oldNormal W.P)
          (slowMultiplierLinearVariation W.oldNormal W.predictedNormal W.P W.V)
          (fun z => (slow_graph_triangularization W.hL hnear hsmall hGraph z).2.1) = 0 := by
  rw [← F.logBlockResponse_restrict hs H,map_neg] at hsolve
  have hv : ((F.restrict hs).slopeResponse (newtonBlockIncrementRestrict hs H)).val = W.V := by
    rw [F.slopeResponse_restrict]
    exact hV
  exact newton_scale_response_pointwise W (F.restrict hs) (newtonBlockIncrementRestrict hs H)
    (newtonRestrict hs d) η hN hP hH hv hη hnear hsmall hGraph hd hsolve

#print axioms newton_scale_response_pointwise
#print axioms newton_scale_response_restricted

end
end CoupledNewtonData
end BasinCrisis
