import Witness.LanfordFlipReferenceCells
import Witness.LanfordFiniteDepthMonotonicity

namespace FeigenbaumTangency.LanfordFlipBox

open Set

/-- The certified limiting coefficient family has a neutral period-two
orbit, without assuming a coefficient function, an unfilled interval,
or a fitted return map. This does not identify a finite-depth physical
flip or connect its daughter cycle to a superstable center. -/
theorem exists_lanford_limiting_neutral_orbit :
    ∃ (p : WienerCoeffs) (g : LanfordCertifiedPhaseGraph p),
      p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordWeightedNewton p=p ∧
      ∃ t∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
        let H := lanfordRealCoeffMap (g.orbit 32 t)
        Function.minimalPeriod H x=2 ∧ deriv (fun y => H (H y)) x= -1 := by
  obtain ⟨p,hp,hN,F,a,ψ,W,U,q,B,g,v,b,P,hΦ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,⟨D⟩⟩ :=
    exists_lanford_certified_negative_family
  have hpB := Metric.ball_subset_closedBall hp
  exact ⟨p,g,hpB,hN,exists_reference_neutral_period_two g hpB hN⟩

#print axioms exists_lanford_limiting_neutral_orbit
end FeigenbaumTangency.LanfordFlipBox
