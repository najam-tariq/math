import NT.DynamicalSystems.BasinCrisis.NewtonFixedPivotWidths
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralThirdPivotSolve
import NT.DynamicalSystems.BasinCrisis.NewtonActiveThirdPivotTransfer

namespace BasinCrisis
namespace CoupledNewtonData
open NewtonOldState
noncomputable section

set_option maxHeartbeats 1700000 in
/-- Solve the normalized free system on fixed strips using the
same outer data as the active solve, then use its third-pivot
comparison on the active free direction. -/
theorem third_pivot_for_active_free
    {s V F J M T H U α γ τ ε ρ C e : ℝ} {n : ℕ}
    (Fixed : NewtonFixedPivotWidths s V F J)
    (Top : NewtonTopSolveWidths s M T) (Log : NewtonLogSolveWidths T H U)
    (hFT : F ≤ T) (hJH : J ≤ H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (test : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (B : CoupledNewtonData (NewtonAnalytic s)) (hB : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (Λ x₀ xμ xν : NewtonAnalytic s) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxμ : newtonFast α Λ xμ = -B.fm) (hxν : newtonFast α Λ xν = -B.fv)
    (Z : NewtonAmbientLogInputs s s α)
    (JF : NewtonAmbientLogInputs F J α) (JA : NewtonAmbientLogInputs T H α)
    (hJF : (Z.restrict Fixed.direction_le Fixed.log_le) = JF)
    (hJA : (Z.restrict Top.to_source.le (Log.direction.trans Top.to_source).le) = JA)
    (hData : AmbientPurePivotBounds JF ε (2*ρ) C (2*ρ) e e (2*ρ))
    (hF : ∀ p, ‖(JF.response Fixed.log p).val‖ ≤ literalLogResponseCost F J ρ C*newtonDirectionSize p)
    (hSmall : ambientPurePivotError F J ε (2*ρ) C (2*ρ) e e (2*ρ) +
      literalLogResponseCost F J ρ C*literalFreeDirectionBudget s V F ε ρ γ n ≤ ε)
    (active : NewtonFreeOverlapSolution (α:=α) B
      (B.reduceSlow (newtonMean (Top.pos.trans Top.to_source)) x₀ xμ xν)
      Top.source.le Top.active.le Top.pos) :
    ε ≤ ‖newtonMean (Log.pos.trans Log.response) (JA.response Log.direction active.direction)‖ := by
  obtain ⟨fixed,_,hNorm⟩ := fixed_free_direction_normalized (Fixed.pos.trans Fixed.log) Fixed.tangent Fixed.slow
    Fixed.gap₁ Fixed.gap₂ hγ hα hn hε hρ test.coeff test.slow test.tangent B hB Λ x₀ xμ xν hΛ hxμ hxν
  have hFbound := checked_fixed_log_pivot (J:=JF) (ε:=ε) (ρ:=ρ) (C:=C) (e:=e)
    Fixed.log Fixed.pos hε hρ hData hF fixed.direction hNorm hSmall
  have hFmove := congrArg (fun Z' : NewtonAmbientLogInputs F J α =>
    ‖newtonMean Fixed.pos (Z'.response Fixed.log fixed.direction)‖) hJF
  have hB₀ : ε ≤ ‖newtonMean Fixed.pos
      ((Z.restrict Fixed.direction_le Fixed.log_le).response Fixed.log fixed.direction)‖ :=
    hFbound.trans_eq hFmove.symm
  have hEq : newtonDirectionRestrict (le_refl F) fixed.direction =
      newtonDirectionRestrict hFT active.direction :=
    fixed.direction_on_overlap active (Fixed.pos.trans Fixed.log) le_rfl hFT hγ hα
  have hMean := ambient_log_mean_on_overlap Z Fixed.direction_le Top.to_source.le Fixed.log_le
    (Log.direction.trans Top.to_source).le Fixed.log Log.direction
    le_rfl hFT le_rfl hJH Fixed.pos Fixed.log fixed.direction active.direction hEq
  have hAct : ε ≤ ‖newtonMean (Fixed.pos.trans_le hJH)
      ((Z.restrict Top.to_source.le (Log.direction.trans Top.to_source).le).response Log.direction active.direction)‖ := hB₀.trans_eq (congrArg (fun z : ℂ => ‖z‖) hMean)
  have hActMove := congrArg (fun Z' : NewtonAmbientLogInputs T H α =>
    ‖newtonMean (Fixed.pos.trans_le hJH) (Z'.response Log.direction active.direction)‖) hJA
  exact hAct.trans_eq hActMove

#print axioms third_pivot_for_active_free

end
end CoupledNewtonData
end BasinCrisis
