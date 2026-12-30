import NT.DynamicalSystems.BasinCrisis.NewtonFixedLiteralThirdPivot
import NT.DynamicalSystems.BasinCrisis.NewtonFreeDirectionOverlap

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

/-- The actual sampled path supplies the complete operator and pure
slow tests needed by the fixed-width witness. -/
theorem literal_logPivot_inputs_from_seed
    {R s α δ ε ρ W r M σ N σ₂ d T H : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α) (seed : NewtonSeedHessianBounds I.ambient W α X.L δ ε r M σ N σ₂)
    (hsW : s ≤ W) (hd : d ≤ r) (hd₀ : 0 ≤ d) (hM : 0 ≤ M)
    (hstate : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (hH : H ≤ s) (hHT : H < T) :
    let J := X.logInputs hT hH
    AmbientPurePivotBounds J ε (2*ρ) M (2*ρ) (σ₂+N*d) (σ₂+N*d) (2*ρ) ∧
      ∀ p, ‖(J.response hHT p).val‖ ≤ literalLogResponseCost T H ρ M*newtonDirectionSize p := by
  have he : 0 ≤ σ₂+N*d := add_nonneg seed.seed_error_nonneg (mul_nonneg seed.third_nonneg hd₀)
  have hHessian := X.literal_logHessian_bounds seed hsW hd hd₀ hM hstate hT hH
  have hData := literal_logPurePivotBounds (C:=M) (e:=σ₂+N*d) X A hlog hT hH he hHessian
  exact ⟨hData,literal_logResponse_bound (C:=M) (e:=σ₂+N*d) X A hlog hT hH hHT hData⟩

set_option maxHeartbeats 950000 in
/-- Package the two fixed cohomology solves as the normalized free
direction that is also used when comparing active widths. -/
theorem fixed_free_direction_normalized
    {s V T α ε ρ γ τ : ℝ} {n : ℕ}
    (hT : 0 < T) (hTV : T < V) (hVs : V < s)
    (hGap₁ : s-V ≤ 1) (hGap₂ : V-T ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hCol : (6+4*ε)*ρ ≤ 1) (hSlow : 4*((6+4*ε)*ρ) ≤ ε)
    (hTang : fixedTangentPivotCost ε (newtonGapCost s V n γ)*((6+4*ε)*ρ) ≤ 1/2)
    (B : CoupledNewtonData (NewtonAnalytic s)) (hB : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (Λ x₀ xμ xν : NewtonAnalytic s) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxμ : newtonFast α Λ xμ = -B.fm) (hxν : newtonFast α Λ xν = -B.fv) :
    let S := B.reduceSlow (newtonMean ((hT.trans hTV).trans hVs)) x₀ xμ xν
    ∃ F : NewtonFreeOverlapSolution (α:=α) B S hVs.le hTV.le hT,
      newtonMean hT F.direction.2.1 = 1 ∧
      newtonDirectionSize (F.direction-newtonPureSlow T) ≤ literalFreeDirectionBudget s V T ε ρ γ n := by
  have hCol₀ : 0 ≤ (6+4*ε)*ρ := by positivity
  let S := B.reduceSlow (newtonMean ((hT.trans hTV).trans hVs)) x₀ xμ xν
  obtain ⟨y,z,hy,hyEq,hz,hzEq,hMean,hClose⟩ := fixed_interior_free_witness hT hTV hVs
    hGap₁ hGap₂ hγ hα hn hε hCol₀ hCol hSlow B hB Λ x₀ xμ xν hΛ hxμ hxν hTang
  let F : NewtonFreeOverlapSolution (α:=α) B S hVs.le hTV.le hT :=
    ⟨y,z,hy,hyEq,hz,hzEq⟩
  exact ⟨F,hMean,hClose⟩

#print axioms literal_logPivot_inputs_from_seed
#print axioms fixed_free_direction_normalized

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
