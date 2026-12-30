import NT.DynamicalSystems.BasinCrisis.NewtonUniformOldState

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α δ ε ρ : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

set_option maxHeartbeats 1300000 in
/-- Solve the three actual expanding responses and the normalized
angular slow response. On a fixed interior work strip the literal
sampled coefficients satisfy both pivot lower bounds with the original
numerical smallness tests. -/
theorem literal_fixed_firstTwo_pivots (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    {W γ τ : ℝ} (hW : 0 < W) (hWs : W < s) (hgap : s-W ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    (hε : 0 < ε) (hsmall₁ : (6+4*ε)*ρ ≤ 1) (hsmall₂ : 4*((6+4*ε)*ρ) ≤ ε)
    (hsmall₃ : fixedTangentPivotCost ε (newtonGapCost s W n γ)*((6+4*ε)*ρ) ≤ 1/2) :
    let B := X.coefficients
    let Λ := X.input.fastDiagonal
    let m := newtonMean (hW.trans hWs)
    ∃ (x₀ xμ xν : NewtonAnalytic s) (yν : NewtonAnalytic W),
      newtonFast α Λ x₀ = B.fastRhs ∧
      newtonFast α Λ xμ = -B.fm ∧ newtonFast α Λ xν = -B.fv ∧
      (ε/2) ≤ ‖m (B.slowColumnM xμ)‖ ∧
      let S := B.reduceSlow m x₀ xμ xν
      let φ := newtonRestrict hWs.le
      newtonMean hW yν = 0 ∧ newtonCohomology W α yν = φ S.slowv ∧
        ‖yν.val‖ ≤ (newtonGapCost s W n γ*fixedSlowAngularCost ε)*((6+4*ε)*ρ) ∧
        (1/2:ℝ) ≤ ‖newtonMean hW ((B.map φ).tangentColumn (mapSlow φ S) yν)‖ := by
  let B := X.coefficients
  let Λ := X.input.fastDiagonal
  let m := newtonMean (hW.trans hWs)
  let c := (6+4*ε)*ρ
  have hc : 0 ≤ c := mul_nonneg (by linarith) A.radius_nonneg
  have hΛ := X.literal_fastDiagonal_lower A
  have hB := X.literal_firstTwo_pivotInputs A hε.le hlog
  obtain ⟨x₀,h₀,_⟩ := newton_analytic_fast_solve (α:=α) Λ B.fastRhs hΛ
  obtain ⟨xμ,hμ,_⟩ := newton_analytic_fast_solve (α:=α) Λ (-B.fm) hΛ
  obtain ⟨xν,hν,_⟩ := newton_analytic_fast_solve (α:=α) Λ (-B.fv) hΛ
  obtain ⟨hSlow,_,_,hDatum⟩ := slow_angular_response_small (hW.trans hWs) hε hc hsmall₁ hsmall₂
    B hB Λ x₀ xμ xν hΛ hμ hν
  have hne : m (B.slowColumnM xμ) ≠ 0 :=
    norm_pos_iff.mp ((half_pos hε).trans_le hSlow)
  let S := B.reduceSlow m x₀ xμ xν
  have hm : m S.slowv = 0 := (B.reduceSlow_mean m x₀ xμ xν hne).2
  obtain ⟨yν,hyMean,hyEq,hyNorm⟩ := newton_cohomology_of_budget hW hWs hgap hγ hα hn le_rfl S.slowv hm
  have hCost : 0 ≤ newtonGapCost s W n γ := by
    unfold newtonGapCost newtonCohomologyLossConstant
    have hgap₀ := sub_pos.mpr hWs
    positivity
  have hSize := (hyNorm.trans (mul_le_mul_of_nonneg_left hDatum hCost)).trans_eq
    (show newtonGapCost s W n γ*(fixedSlowAngularCost ε*c) =
      (newtonGapCost s W n γ*fixedSlowAngularCost ε)*c by ring)
  have hTan := fixed_interior_tangent_pivot hW le_rfl hWs hgap hγ hα hn hε hc hsmall₁ hsmall₂
    B hB Λ x₀ xμ xν hΛ hμ hν hsmall₃ yν hyMean hyEq
  exact ⟨x₀,xμ,xν,yν,h₀,hμ,hν,hSlow,hyMean,hyEq,hSize,hTan⟩

#print axioms literal_fixed_firstTwo_pivots

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
