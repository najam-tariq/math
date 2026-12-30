import Witness.LanfordSignedDepth32Crossing
import Witness.LanfordActualSignedUniformLocal

namespace FeigenbaumTangency
open Set Filter Function Polynomial
open scoped Topology
noncomputable section

/-- A signed analytic Lanford family realizes the verified bracket in
the scaling limit. Both signs of a given scaled amplitude have the same
limiting real return on the nonzero comparison interval. -/
theorem exists_lanford_actual_signed_depth32_limit :
    ∃ p ∈ Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
          (4669201609101:ℝ)/10^12 ≤ g.lam ∧ g.lam ≤ (4669201609105:ℝ)/10^12 ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c < 0, ∀ s ∈ Icc lanfordDepth32Low lanfordDepth32High, ∃ A > 0,
            g.κ (g.seedCoord s)=c*A^2 ∧
            ∀ σ : ℝ, |σ|=A →
              OldMovingLimit (fun n => finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ)
                (n+32) (σ*((Real.sqrt g.lam)⁻¹)^n)) (lanfordRealCoeffMap (g.orbit 32 s)) := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,_,Φ,hLo,hHi,_,_,_,hAn,c,hc,β,hβ,_,hLocal,_,_⟩ :=
    exists_lanford_actual_signed_uniform_local_phase
  have hr : 0 < lanfordPhaseRadius := by rw [lanfordPhaseRadius_eq]; norm_num
  obtain ⟨η,hη,hηr,hMatch⟩ := inverse_phase_exists_matching_time hr g.K_nonneg hc.ne hβ g.phase_quad
  refine ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,Φ,hLo,hHi,hAn,c,hc,
    g.realize_depth32_limit (Metric.ball_subset_closedBall hp) hNewton hc hη (fun x hx hs => ?_)⟩
  obtain ⟨hClose,τ,hτ,hτβ,hEq⟩ := hMatch x hx hs
  refine ⟨τ,hτ,hEq,fun σ hσ ε hε => ?_⟩
  have hσβ : |σ| ≤ β := by rw [hσ]; simpa only [abs_of_pos hτ] using hτβ
  have hSq : σ^2=τ^2 := by rw [←sq_abs σ,hσ]
  filter_upwards [hLocal ε hε] with n hn
  exact hn σ hσβ x (hx.trans hηr) hClose (by rwa [hSq])

/-- At fixed scaled amplitudes the two verified sides of the bracket lift
to opposite signs for the actual analytic family, on both time branches. -/
theorem exists_lanford_actual_signed_depth32_bracket :
    ∃ F v b : ℝ → ℝ, ∃ Φ : ℝ → ℝ → ℝ, ∃ lam : ℝ,
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      AnalyticQuadraticConjugateData F v b Φ ∧ ∃ ANeg > 0, ∃ APos > 0,
        ∀ᶠ n : ℕ in atTop, (∀ σ : ℝ, |σ|=ANeg →
          finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) (n+32)
            (σ*((Real.sqrt lam)⁻¹)^n) 1 < 0) ∧
        ∀ σ : ℝ, |σ|=APos →
          0 < finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) (n+32)
            (σ*((Real.sqrt lam)⁻¹)^n) 1 := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,Φ,hlo,hhi,hAn,c,hc,hlim⟩ :=
    exists_lanford_actual_signed_depth32_limit
  have hI : lanfordDepth32Low ≤ lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  obtain ⟨ANeg,hANeg,_,hNeg⟩ := hlim _ (left_mem_Icc.mpr hI)
  obtain ⟨APos,hAPos,_,hPos⟩ := hlim _ (right_mem_Icc.mpr hI)
  obtain ⟨_,_,_,hLow,hHigh,_,_⟩ := lanford_phase_certified_depth32_bracket
    (Metric.ball_subset_closedBall hp) hNewton g
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hZNeg : lanfordRealCoeffMap (g.orbit 32 lanfordDepth32Low) 1 < 0 :=
    hLow.trans_lt (by norm_num)
  have hZPos : 0 < lanfordRealCoeffMap (g.orbit 32 lanfordDepth32High) 1 :=
    (by norm_num : (0:ℝ) < 1/10^8).trans_le hHigh
  have evNeg (σ : ℝ) (hσ : |σ|=ANeg) := (hNeg σ hσ 1 h1 one_ne_zero (fun _ => 1)
    tendsto_const_nhds (Filter.Eventually.of_forall (fun _ => h1))).eventually (gt_mem_nhds hZNeg)
  have evPos (σ : ℝ) (hσ : |σ|=APos) := (hPos σ hσ 1 h1 one_ne_zero (fun _ => 1)
    tendsto_const_nhds (Filter.Eventually.of_forall (fun _ => h1))).eventually (lt_mem_nhds hZPos)
  refine ⟨F,v,b,Φ,g.lam,hlo,hhi,hAn,ANeg,hANeg,APos,hAPos,?_⟩
  filter_upwards [evNeg ANeg (abs_of_pos hANeg), evNeg (-ANeg) (by rw [abs_neg,abs_of_pos hANeg]),
    evPos APos (abs_of_pos hAPos), evPos (-APos) (by rw [abs_neg,abs_of_pos hAPos])] with n h₁ h₂ h₃ h₄
  have hCases (σ A : ℝ) (h : |σ|=A) : σ=A ∨ σ=-A := by
    by_cases hσ : 0 ≤ σ
    · exact Or.inl ((abs_of_nonneg hσ).symm.trans h)
    · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_neg (lt_of_not_ge hσ)).symm.trans h))
  exact ⟨fun σ hσ => by rcases hCases σ ANeg hσ with rfl | rfl; exacts [h₁,h₂],
    fun σ hσ => by rcases hCases σ APos hσ with rfl | rfl; exacts [h₃,h₄]⟩

#print axioms exists_lanford_actual_signed_depth32_limit
#print axioms exists_lanford_actual_signed_depth32_bracket

end
end FeigenbaumTangency
