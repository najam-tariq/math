import NT.DynamicalSystems.BasinCrisis.NewtonUniformThirdPivotData
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalActiveStep
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeInterior

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α δ ε ρ C e T H : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

def literalLogResponseCost (T H ρ C : ℝ) : ℝ :=
  (5/3)*(3+6*(2*ρ))*max (2/((T-H)/2)) (8*C)

theorem literalLogResponseCost_nonneg (hHT : H < T) (hρ : 0 ≤ ρ) :
    0 ≤ literalLogResponseCost T H ρ C := by
  unfold literalLogResponseCost
  have h := half_pos (sub_pos.mpr hHT)
  exact mul_nonneg (by positivity) ((div_nonneg (by norm_num) h.le).trans (le_max_left _ _))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem literal_logResponse_bound (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (hH : H ≤ s) (hHT : H < T)
    (hData : AmbientPurePivotBounds (X.logInputs hT hH) ε (2*ρ) C (2*ρ) e e (2*ρ))
    (p : NewtonDirections (NewtonAnalytic T)) :
    ‖((X.logInputs hT hH).response hHT p).val‖ ≤ literalLogResponseCost T H ρ C*newtonDirectionSize p := by
  let J := X.logInputs hT hH
  let u := J.phys p
  let D := newtonDirectionSize p
  have hD := newtonDirectionSize_nonneg p
  have hv : newtonVectorSup u.1 ≤ 2*D := by
    apply newtonVectorSup_le_of_eval (by positivity)
    intro z
    let w := stripInclusion hT z
    let t := newtonVectorEval (newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k)) z
    let P := (newtonRestrict hT X.slowFrame.P).val z
    let a := (newtonRestrict hT X.scaleLog).val z
    have htEq : X.samples.tangent (stripTranslation s (-α) w) = t :=
      X.tangent_unshift_eval w
    have ht : t.1 ≠ 0 := by
      rw [← htEq]
      exact X.samples.tangent_ne _
    have ht₁ : ‖t-newtonTangentUnit‖ ≤ 1/16 := by
      rw [← htEq]
      exact ((X.literal_frame_near A hlog).tangent _).trans A.radius_small
    have hP : ‖P‖ ≤ 1/16 := ((X.slowFrame.P.val.norm_coe_le_norm w).trans
      (X.literal_slope_small A)).trans A.radius_small
    have ha : ‖a‖ ≤ 1/16 := ((X.scaleLog.val.norm_coe_le_norm w).trans hlog).trans A.radius_small
    change ‖newtonVectorEval (X.correctionVector hT p) z‖ ≤ _
    rw [X.correctionVector_frame hT p z ht]
    exact (newtonCoupledFrame_forward_small ht ht₁ hP ha _).trans
      (mul_le_mul_of_nonneg_left (newtonDirectionAt_norm p z) (by norm_num))
  have hC : 0 ≤ C := (newtonVectorSup_nonneg J.fastTable.statePhase).trans hData.tableFast.statePhase
  have hd := (newtonDirectionSize_le p _).1 (le_refl D)
  have hm : ‖u.2.1‖ ≤ D := hd.2.2.2.1
  have hn : ‖u.2.2‖ ≤ D := hd.2.2.2.2
  have h₁ : newtonVectorSup u.1 / ((T-H)/2) ≤ (2/((T-H)/2))*D :=
    (div_le_div_of_nonneg_right hv (half_pos (sub_pos.mpr hHT)).le).trans_eq (by ring)
  have h₂ : C*(3*newtonVectorSup u.1+‖u.2.1‖+‖u.2.2‖) ≤ (8*C)*D := by
    have hb : 3*newtonVectorSup u.1+‖u.2.1‖+‖u.2.2‖ ≤ 8*D := by linarith
    exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by ring)
  have hb : max (newtonVectorSup u.1 / ((T-H)/2))
      (C*(3*newtonVectorSup u.1+‖u.2.1‖+‖u.2.2‖)) ≤ max (2/((T-H)/2)) (8*C)*D := by
    exact max_le (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD))
  have hResp := newtonAmbientLogResponse_width_bound hHT J.F J.k J.tangent J.fast J.slow
    J.tangentWide J.PWide J.scaleWide J.fastTable J.slowTable hData.reciprocal hData.tangentFast
    hData.tangentSlow hData.phaseFast hData.phaseSlow hData.tableFast hData.tableSlow p
  rw [← J.response_is_ambient hHT] at hResp
  let D' := max (newtonVectorSup u.1 / ((T-H)/2))
    (C*(3*newtonVectorSup u.1+‖u.2.1‖+‖u.2.2‖))
  change ‖(J.response hHT p).val‖ ≤ (5/3)*((3+6*(2*ρ))*D') at hResp
  have hfactor : 0 ≤ (5/3:ℝ)*(3+6*(2*ρ)) := by have hρ := A.radius_nonneg; positivity
  rw [← mul_assoc] at hResp
  exact hResp.trans ((mul_le_mul_of_nonneg_left hb hfactor).trans_eq
    (by unfold literalLogResponseCost; ring))

/-- Numerical third-pivot test after the sampled data and operator
bound have been certified. Keeping the input record abstract avoids
unfolding the chosen slow frame when comparing the same response. -/
theorem checked_fixed_log_pivot {J : NewtonAmbientLogInputs T H α}
    (hHT : H < T) (hH₀ : 0 < H) (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hData : AmbientPurePivotBounds J ε (2*ρ) C (2*ρ) e e (2*ρ))
    (hJ : ∀ q, ‖(J.response hHT q).val‖ ≤ literalLogResponseCost T H ρ C*newtonDirectionSize q)
    (p : NewtonDirections (NewtonAnalytic T)) {d : ℝ}
    (hp : newtonDirectionSize (p-newtonPureSlow T) ≤ d)
    (hsmall : ambientPurePivotError T H ε (2*ρ) C (2*ρ) e e (2*ρ) +
      literalLogResponseCost T H ρ C*d ≤ ε) :
    ε ≤ ‖newtonMean hH₀ (J.response hHT p)‖ := by
  have herr := ambient_pure_log_error (B:=2*ρ) (C:=C) (d:=2*ρ) (a:=e) (b:=e) (η:=2*ρ)
    hHT hε J hData
  exact fixed_log_pivot_from_free_direction (L:=literalLogResponseCost T H ρ C) (d:=d)
    hH₀ hε (literalLogResponseCost_nonneg (C:=C) hHT hρ) p (J.response hHT) hJ hp herr hsmall

set_option maxHeartbeats 1100000 in
theorem literal_fixed_log_pivot (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (hH : H ≤ s) (hHT : H < T) (hH₀ : 0 < H) (hε : 0 < ε)
    (hData : AmbientPurePivotBounds (X.logInputs hT hH) ε (2*ρ) C (2*ρ) e e (2*ρ))
    (p : NewtonDirections (NewtonAnalytic T)) {d : ℝ}
    (hp : newtonDirectionSize (p-newtonPureSlow T) ≤ d)
    (hsmall : ambientPurePivotError T H ε (2*ρ) C (2*ρ) e e (2*ρ) +
      literalLogResponseCost T H ρ C*d ≤ ε) :
    ε ≤ ‖newtonMean hH₀ ((X.logInputs hT hH).response hHT p)‖ :=
  checked_fixed_log_pivot (J:=X.logInputs hT hH) (ε:=ε) (ρ:=ρ) (C:=C) (e:=e)
    hHT hH₀ hε A.radius_nonneg
    hData (literal_logResponse_bound (ε:=ε) (C:=C) (e:=e) X A hlog hT hH hHT hData) p (d:=d) hp hsmall

def literalFreeDirectionBudget (s V T ε ρ γ : ℝ) (n : ℕ) : ℝ :=
  fixedFreeDirectionCost (3/2) (1+4/ε) (newtonGapCost s V n γ*fixedSlowAngularCost ε)
    (4/ε) (newtonGapCost V T n γ)*((6+4*ε)*ρ)

#print axioms literal_logResponse_bound
#print axioms literal_fixed_log_pivot

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
