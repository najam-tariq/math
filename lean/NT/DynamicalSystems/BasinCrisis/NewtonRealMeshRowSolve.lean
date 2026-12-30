import NT.DynamicalSystems.BasinCrisis.NewtonFixedToActiveProvider
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport

namespace BasinCrisis
namespace CoupledNewtonData

open NewtonOldState
noncomputable section

/-- The real four-row correction on the active log width. Keeping the
height operator linear and abstract here avoids unfolding the frozen
slow frame while choosing the real correction. -/
def NewtonRealHeightRows {T H U α : ℝ} (B : CoupledNewtonData (NewtonAnalytic T))
    (Λ : NewtonAnalytic T) (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g : NewtonAnalytic H) (hUH : U ≤ H) (hU : 0 < U) (K E : ℝ) : Prop :=
  ∃ (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U),
    NewtonDirectionReal p ∧ NewtonStripReal η ∧
    B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p ∧
    newtonMean hU η = 0 ∧
    (newtonCohomology U α η + newtonRestrict hUH (J p) = newtonRestrict hUH g) ∧
    newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E ∧
    ∀ hT : 0 < T, newtonMean hT p.2.2.1 = 0

theorem real_height_rows_of_complex {T H U α K E : ℝ}
    (B : CoupledNewtonData (NewtonAnalytic T)) (Λ : NewtonAnalytic T)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g : NewtonAnalytic H) (hUH : U ≤ H) (hU : 0 < U)
    (hB : NewtonRealCoefficients B) (hΛ : NewtonStripReal Λ)
    (hJ : ∀ p, J (newtonReflectDirection p) = newtonReflect (J p)) (hg : NewtonStripReal g)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (ht : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p)
    (hm : newtonMean hU η = 0)
    (hs : newtonCohomology U α η + newtonRestrict hUH (J p) = newtonRestrict hUH g)
    (hp : newtonDirectionSize p ≤ K^46*E) (hη : ‖η.val‖ ≤ K^48*E)
    (hpt : ∀ hT : 0 < T, newtonMean hT p.2.2.1 = 0) :
    NewtonRealHeightRows (α:=α) B Λ J g hUH hU K E := by
  obtain ⟨hpr,hηr,htr,hmr,hsr,hp₁,hη₁⟩ := @newton_real_correction T H U α hU hUH
    B Λ hB hΛ J hJ g hg p η ht hm hs
  have htR (hT : 0 < T) : newtonMean hT (newtonRealDirection p).2.2.1 = 0 := by
    change newtonMean hT ((1/2:ℂ) • (p.2.2.1+newtonReflect p.2.2.1)) = 0
    rw [map_smul,map_add,newtonReflect_mean,hpt,map_zero,add_zero,smul_zero]
  exact ⟨newtonRealDirection p,newtonRealAverage η,hpr,hηr,htr,hmr,hsr,hp₁.trans hp,hη₁.trans hη,htR⟩

set_option maxHeartbeats 2000000 in
/-- Assemble the real step from the fixed pivot comparison and both
active solves. The real solve keeps the active height width and
retains the exact equation for subsequent restriction. -/
theorem real_mesh_rows_from_fixed
    {s V F J M T H U α ε ρ γ τ C e K E : ℝ} {n : ℕ}
    (Fixed : NewtonFixedPivotWidths s V F J)
    (Top : NewtonTopSolveWidths s M T) (Log : NewtonLogSolveWidths T H U)
    (hFT : F ≤ T) (hJH : J ≤ H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hK : 2 ≤ K) (hE : 0 ≤ E) (hKs : K⁻¹ ≤ ε/2)
    (hGap₁ : newtonGapCost s M n γ ≤ K) (hGap₂ : newtonGapCost M T n γ ≤ K)
    (hGap₃ : newtonGapCost H U n γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖) (hNear : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (hCoef : NewtonColumnsBound B K) (hRhs : NewtonResidualsBound B E)
    (test : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (Z : NewtonAmbientLogInputs s s α)
    (JF : NewtonAmbientLogInputs F J α) (JA : NewtonAmbientLogInputs T H α)
    (hJF : (Z.restrict Fixed.direction_le Fixed.log_le) = JF)
    (hJA : (Z.restrict Top.to_source.le (Log.direction.trans Top.to_source).le) = JA)
    (hData : AmbientPurePivotBounds JF ε (2*ρ) C (2*ρ) e e (2*ρ))
    (hF : ∀ p, ‖(JF.response Fixed.log p).val‖ ≤ literalLogResponseCost F J ρ C*newtonDirectionSize p)
    (hSmall : ambientPurePivotError F J ε (2*ρ) C (2*ρ) e e (2*ρ) +
      literalLogResponseCost F J ρ C*literalFreeDirectionBudget s V F ε ρ γ n ≤ ε)
    (hA : ∀ p, ‖(JA.response Log.direction p).val‖ ≤ K*newtonDirectionSize p)
    (uH : NewtonAnalytic H)
    (hg : ‖(-newtonSampleScaleDefect JA.F uH).val‖ ≤ E)
    (hBReal : NewtonRealCoefficients B) (hΛReal : NewtonStripReal Λ)
    (hJAreal : JA.Real) (hgReal : NewtonStripReal (-newtonSampleScaleDefect JA.F uH)) :
    NewtonRealHeightRows (α:=α) (B.map (newtonRestrict Top.to_source.le)) (newtonRestrict Top.to_source.le Λ)
      (JA.response Log.direction) (-newtonSampleScaleDefect JA.F uH) Log.response.le Log.pos K E := by
  let φ := newtonRestrict Top.to_source.le
  let R := JA.response Log.direction
  let g := -newtonSampleScaleDefect JA.F uH
  have hThird (x0 xm xv : NewtonAnalytic s) (_ : newtonFast α Λ x0 = B.fastRhs)
      (hxμ : newtonFast α Λ xm = -B.fm) (hxν : newtonFast α Λ xv = -B.fv)
      (free : NewtonFreeOverlapSolution (α:=α) B
        (B.reduceSlow (newtonMean (Top.pos.trans Top.to_source)) x0 xm xv)
        Top.source.le Top.active.le Top.pos) :
      K⁻¹ ≤ ‖newtonMean (Log.pos.trans Log.response) (R free.direction)‖ :=
    hKs.trans ((show ε/2 ≤ ε by linarith).trans
      (@third_pivot_for_active_free s V F J M T H U α γ τ ε ρ C e n
        Fixed Top Log hFT hJH hγ hα hn hε hρ test B hNear
        Λ x0 xm xv hΛ hxμ hxν Z JF JA hJF hJA hData hF hSmall free))
  obtain ⟨p,η,ht,hm,hs,hp,hη,x0,xm,xv,_,_,_,Q,b,hpEq,_⟩ := @four_row_budget_of_pivots s M T H U V α ε ρ γ τ K E n Top Log
    ((Fixed.pos.trans Fixed.log).trans Fixed.tangent) Fixed.slow Fixed.gap₁ hγ hα hn
    hε hρ hK hE hKs hGap₁ hGap₂ hGap₃ B Λ hΛ hNear hCoef hRhs test R hA g hg hThird
  have hpT (hT : 0 < T) : newtonMean hT p.2.2.1 = 0 := by
    rw [hpEq]
    change newtonMean hT (Q.t0+b • Q.tq) = 0
    rw [map_add,map_smul,show newtonMean hT Q.t0 = 0 from Q.t0Mean,
      show newtonMean hT Q.tq = 0 from Q.tqMean,smul_zero,add_zero]
  exact @real_height_rows_of_complex T H U α K E (B.map φ) (φ Λ) R g Log.response.le Log.pos
    (hBReal.restrict Top.to_source.le) (newtonStripReal_restrict Top.to_source.le hΛReal)
    (JA.response_reflect hJAreal Log.direction) hgReal p η ht hm hs hp hη hpT

#print axioms real_height_rows_of_complex
#print axioms real_mesh_rows_from_fixed

end
end CoupledNewtonData
end BasinCrisis
