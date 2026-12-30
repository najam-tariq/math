import Witness.LanfordDenseCoefficientJets
import Witness.LanfordAnalyticResidual
import Witness.LanfordSmoothRealFredholm

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Exact intertwining on all coefficient directions, with
the complete old real jet norm on the target. -/
theorem LanfordBranchSetup.realJetLinearReturn_intertwines_coefficient
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) (v : WienerCoeffs) :
    B.realJetLinearReturn 4 (oldCoeffJetLinear v)=oldCoeffJetLinear (lanfordReturnDerivative p v) := by
  let g := oldCoeffSmoothDirection v
  let pmap := lanfordRealCoeffMap p
  let edir := lanfordRealCoeffDirection v
  have hg : EqOn g.val edir (Icc (-1:ℝ) 1) := oldCoeffSmoothDirection_eqOn v
  have hLocal (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : F =ᶠ[𝓝 x] pmap :=
    (B.agrees_near_old x hx).trans (oldCoeffMap_germ hx)
  have hFe (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : F x=pmap x := (hLocal x hx).eq_of_nhds
  have hT : EqOn (normalizedRealReturnTangent F g.val)
      (normalizedRealReturnTangent pmap edir) (Icc (-1:ℝ) 1) := by
    intro x hx
    have h1 : (1:ℝ)∈Icc (-1) 1 := by norm_num
    have hU := B.real_tangent_inner_maps.1 hx
    have hV := B.real_tangent_inner_maps.2 hx
    have h1F := hFe 1 h1
    have hUF := hFe _ hU
    have hVF := hFe _ hV
    have hUd := (hLocal _ hU).deriv_eq
    have hVd := (hLocal _ hV).deriv_eq
    have h1G := hg h1
    have hUG := hg hU
    have hVG := hg hV
    rw [normalizedRealReturnTangent_apply,normalizedRealReturnTangent_apply]
    dsimp only
    rw [h1G,hUG,hVG,hUd,hVd]
    unfold normalizedRealReturn
    dsimp only at hUF hVF ⊢
    rw [hVF,hUF,h1F]
  let G := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero g
  have hG : EqOn G.val (lanfordRealCoeffDirection (lanfordReturnDerivative p v)) (Icc (-1:ℝ) 1) :=
    fun x hx => (hT hx).trans (lanfordReturnDerivative_real_intertwines hp v (abs_le.mpr hx)).symm
  change B.realJetLinearReturn 4 (oldRealJetDense 4 g)=oldCoeffJet (lanfordReturnDerivative p v)
  rw [B.realJetLinearReturn_dense]
  exact (oldCoeffJet_eq_of_eqOn G hG).symm

theorem LanfordBranchSetup.realJetResidual_intertwines_coefficient
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) (μ : ℝ) (v : WienerCoeffs) :
    μ • oldCoeffJetLinear v-B.realJetLinearReturn 4 (oldCoeffJetLinear v)=
      oldCoeffJetLinear (μ • v-lanfordReturnDerivative p v) := by
  rw [B.realJetLinearReturn_intertwines_coefficient hp v,map_sub,map_smul]

/-- Analytic surjectivity excludes a real spectral point
on the smooth completion. The dense range criterion
requires no a priori bound on the coefficient readout. -/
theorem LanfordBranchSetup.realJet_inverse_from_coefficient_surjectivity
    {p : WienerCoeffs} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q)
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) {μ : ℝ} (hμ : (3:ℝ)/5 < |μ|)
    (hSurj : ∀ w : WienerCoeffs, ∃ v, μ • v-lanfordReturnDerivative p v=w) :
    ∃ R : CompletedOldRealJets 4→L[ℝ] CompletedOldRealJets 4,
      (∀ x, R (μ • x-B.realJetLinearReturn 4 x)=x) ∧
      (∀ x, μ • R x-B.realJetLinearReturn 4 (R x)=x) := by
  have hH := lanford_enclosure_of_weighted_dist (Metric.ball_subset_closedBall hp)
  apply B.realJetLinearReturn_inverse_of_dense_range hH hμ
  intro x
  apply closure_mono _ (oldCoeffJetLinear_denseRange x)
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := hSurj w
  refine ⟨oldCoeffJetLinear v,?_⟩
  change μ • oldCoeffJetLinear v-B.realJetLinearReturn 4 (oldCoeffJetLinear v)=oldCoeffJetLinear w
  rw [B.realJetResidual_intertwines_coefficient hp,hv]

/-- Outside the analytic stable bound the completed real
operator has precisely the one possible exceptional real
parameter supplied by its expanding coefficient line. -/
theorem exists_lanford_real_inverse_off_expanding_parameter :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs),
          (7:ℝ)/2≤lam ∧ ell e=1 ∧ lanfordReturnDerivative p e=lam • e ∧
          ∀ μ : ℝ, (49:ℝ)/50 < |μ| → μ≠lam →
            ∃ R : CompletedOldRealJets 4→L[ℝ] CompletedOldRealJets 4,
              (∀ x, R (μ • x-B.realJetLinearReturn 4 x)=x) ∧
              (∀ x, μ • R x-B.realJetLinearReturn 4 (R x)=x) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,_,_⟩ := exists_lanford_real_fixed_point_certified
  have hpB : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall.mpr hp
  have hpO := lanford_certified_fixed_point_mem_open_ball hpB hFix
  obtain ⟨ell,e,lam,hLam,he,_,hAe,hL,_,hPow⟩ := lanfordReturn_derivative_hyperbolic hpB
  refine ⟨p,hpO,hFix,F,a,ψ,W,U,q,B,lam,ell,e,hLam,he,hAe,?_⟩
  intro μ hμ hμl
  apply B.realJet_inverse_from_coefficient_surjectivity hpO (lt_trans (by norm_num) hμ)
  intro w
  exact (residual_coefficient_range_of_power_decay (by norm_num) (by norm_num)
    he hAe hL hPow hμ w).mpr (fun h => (hμl h).elim)

#print axioms LanfordBranchSetup.realJetLinearReturn_intertwines_coefficient
#print axioms exists_lanford_real_inverse_off_expanding_parameter
end
end FeigenbaumTangency
