import Witness.LanfordComplexAnalyticResidual
import Witness.LanfordComplexPairFredholm
import Witness.LanfordRealSpectralNormal

namespace FeigenbaumTangency
open Set Filter Function
noncomputable section

abbrev CompletedRealJetPair := CompletedOldRealJets 4 × CompletedOldRealJets 4
abbrev CoefficientPair := WienerCoeffs × WienerCoeffs

private def oldCoeffPairJets : CoefficientPair →ₗ[ℝ] CompletedRealJetPair :=
  oldCoeffJetLinear.prodMap oldCoeffJetLinear

private theorem oldCoeffPairJets_apply (x : CoefficientPair) :
    oldCoeffPairJets x=(oldCoeffJetLinear x.1,oldCoeffJetLinear x.2) := rfl

private theorem oldCoeffPairJets_dense : DenseRange oldCoeffPairJets :=
  oldCoeffJetLinear_denseRange.prodMap oldCoeffJetLinear_denseRange

private theorem oldCoeffPairJets_scale (z : ℂ) (x : CoefficientPair) :
    oldCoeffPairJets (complexPairScale z x)=complexPairScale z (oldCoeffPairJets x) := by
  simp only [oldCoeffPairJets_apply,complexPairScale_apply,map_smul,map_add,map_sub]

/-- The actual completed real return acting on the two
coordinates of its complexification. -/
def LanfordBranchSetup.completedPairReturn
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q) :
    CompletedRealJetPair →L[ℝ] CompletedRealJetPair :=
  @realPairMap (CompletedOldRealJets 4) (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4)

theorem LanfordBranchSetup.completedPairReturn_apply
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (x : CompletedRealJetPair) :
    B.completedPairReturn x=(B.realJetLinearReturn 4 x.1,B.realJetLinearReturn 4 x.2) := rfl

private theorem LanfordBranchSetup.completedPairReturn_intertwines
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) (x : CoefficientPair) :
    B.completedPairReturn (oldCoeffPairJets x)=
      oldCoeffPairJets (realPairMap (lanfordReturnDerivative p) x) := by
  simp only [LanfordBranchSetup.completedPairReturn_apply,oldCoeffPairJets_apply,
    realPairMap_apply,B.realJetLinearReturn_intertwines_coefficient hp]

private theorem LanfordBranchSetup.completedPairResidual_dense_of_coeff
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) (z : ℂ)
    (hSurj : Function.Surjective (fun x : CoefficientPair =>
      complexPairScale z x-realPairMap (lanfordReturnDerivative p) x)) :
    DenseRange (fun x : CompletedRealJetPair => complexPairScale z x-B.completedPairReturn x) := by
  intro x
  apply closure_mono _ (oldCoeffPairJets_dense x)
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := hSurj w
  refine ⟨oldCoeffPairJets v,?_⟩
  change complexPairScale z (oldCoeffPairJets v)-B.completedPairReturn (oldCoeffPairJets v)=oldCoeffPairJets w
  have hSub (a b : CoefficientPair) :
      oldCoeffPairJets (a-b)=oldCoeffPairJets a-oldCoeffPairJets b := by
    apply Prod.ext
    · exact map_sub oldCoeffJetLinear a.1 b.1
    · exact map_sub oldCoeffJetLinear a.2 b.2
  rw [←oldCoeffPairJets_scale,B.completedPairReturn_intertwines hp,←hSub]
  exact congrArg oldCoeffPairJets hv

/-- The completed jet resolvent transfers from analytic
coefficients to the old real pair for every complex
scalar outside the controlled disk where coefficient
surjectivity is known. -/
theorem LanfordBranchSetup.completedPairInverse_of_coefficient_surjective
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) {z : ℂ}
    (hz : (9:ℝ)/10 < ‖z‖)
    (hSurj : Function.Surjective (fun x : CoefficientPair =>
      complexPairScale z x-realPairMap (lanfordReturnDerivative p) x)) :
    ∃ R : CompletedRealJetPair→L[ℝ] CompletedRealJetPair,
      (∀ x, R (complexPairScale z x-B.completedPairReturn x)=x) ∧
      (∀ x, complexPairScale z (R x)-B.completedPairReturn (R x)=x) ∧
      (∀ w x, R (complexPairScale w x)=complexPairScale w (R x)) := by
  have hH := lanford_enclosure_of_weighted_dist (Metric.ball_subset_closedBall hp)
  obtain ⟨Q,K,hSplit,hQ,hK,_⟩ := B.realJetLinearReturn_contract_plus_compact hH
  have hD := B.completedPairResidual_dense_of_coeff hp z hSurj
  have hz' : ((3:ℝ)/2)*((3:ℝ)/5)<‖z‖ := by norm_num at *; exact hz
  obtain ⟨R,hL,hR⟩ :=
    @complex_pair_inverse_of_dense_range (CompletedOldRealJets 4)
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      (by exact completedOldRealJets_completeSpace 4) (B.realJetLinearReturn 4) Q K
      hSplit hK (3/5) (by norm_num) hQ z hz' hD
  refine ⟨R,hL,hR,?_⟩
  exact @complex_pair_inverse_commutes_scale (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (by exact completedOldRealJets_completeSpace 4) (B.realJetLinearReturn 4) z R hL hR

#print axioms LanfordBranchSetup.completedPairInverse_of_coefficient_surjective
end
end FeigenbaumTangency
