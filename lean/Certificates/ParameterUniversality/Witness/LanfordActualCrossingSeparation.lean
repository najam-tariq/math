import Witness.LanfordActualSignedUniformLocal
import Witness.LanfordActualRawShell
import Witness.LanfordExtendedCrossingComplete

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Both signed time families have a common depth-independent Lipschitz
bound on the extended crossing after the exact backward matching and
all 32 forward returns. This is the actual endpoint, not its limit. -/
theorem exists_lanford_actual_extended_crossing_separation :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
          (4669201609101:ℝ)/10^12 ≤ g.lam ∧ g.lam ≤ (4669201609105:ℝ)/10^12 ∧
          PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧
          ContDiff ℝ shapeSmoothOrder v ∧ IsOddField v ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c<0, ∃ K≥0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
            ∀ s∈Icc lanfordDepth32Low ((5:ℝ)/12),
            ∀ t∈Icc lanfordDepth32Low ((5:ℝ)/12), ∀ x∈lanfordOldInterval,
              let G := oddQuadraticConjugate F v Φ
              let A := g.trialAmplitude c
              let qₙ := ((Real.sqrt g.lam)⁻¹)^n
              |finiteNormalizedTimeReturn G (n+32) (d*A t*qₙ) x-
                finiteNormalizedTimeReturn G (n+32) (d*A s*qₙ) x|≤K*|A t-A s| := by
  obtain ⟨p,hp,hN,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hS,hOdd,hAn,c,hc,β,hβ,C,
    hMatch,hPrefix,hTip,K,hK,hPair⟩ := exists_lanford_actual_signed_uniform_local_phase_and_pairs
  let I := Icc lanfordDepth32Low ((5:ℝ)/12)
  have hI : IsCompact I := isCompact_Icc
  have hie : I⊆lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  have hip : I⊆Ioc (0:ℝ) (5/12) := fun x hx =>
    ⟨(by norm_num [lanfordDepth32Low] : 0<lanfordDepth32Low).trans_le hx.1,hx.2⟩
  have hIt := g.actual_moving_itinerary_with_tip_and_pairs (N:=32) (Metric.ball_subset_closedBall hp)
    hN hI hip hc hβ hMatch hPrefix (fun j hj s hs =>
      g.extended_reference_windows (Metric.ball_subset_closedBall hp) hN j hj s (hie hs))
  obtain ⟨Kneg,hKneg,hNeg⟩ := (hIt (-1) (by norm_num)).2.2.2 C K hK hTip hPair
  obtain ⟨Kpos,hKpos,hPos⟩ := (hIt 1 (by norm_num)).2.2.2 C K hK hTip hPair
  refine ⟨p,hp,hN,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hS,hOdd,hAn,c,hc,
    max Kneg Kpos,hKneg.trans (le_max_left _ _),?_⟩
  filter_upwards [hNeg,hPos] with n hn hp d hd s hs t ht x hx
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hd with rfl|rfl
  · exact (hp s hs t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · exact (hn s hs t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

#print axioms exists_lanford_actual_extended_crossing_separation

end
end FeigenbaumTangency
