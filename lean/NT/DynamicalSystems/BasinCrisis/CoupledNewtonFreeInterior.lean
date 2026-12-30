import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeDirection

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Construct the free response once at two fixed interior widths.
The bounds depend on the two fixed losses and the coefficient
perturbation, and never on the residual or the active Newton mesh. -/
theorem fixed_interior_free_witness {R W V α γ τ ε δ : ℝ}
    (hV : 0 < V) (hVW : V < W) (hWR : W < R)
    (hRS : R-W ≤ 1) (hSV : W-V ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : 4*δ ≤ ε)
    (B : CoupledNewtonData (NewtonAnalytic R)) (hB : NearFirstTwoPivots B ε δ)
    (Λ x0 xm xv : NewtonAnalytic R) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxm : newtonFast α Λ xm = -B.fm) (hxv : newtonFast α Λ xv = -B.fv)
    (hSmall : fixedTangentPivotCost ε (newtonGapCost R W p γ)*δ ≤ 1/2) :
    let ψ := newtonRestrict hWR.le
    let φ := newtonRestrict hVW.le
    let hW := hV.trans hVW
    let SR := B.reduceSlow (newtonMean (hW.trans hWR)) x0 xm xv
    let BW := B.map ψ
    let SW := mapSlow ψ SR
    ∃ (Y : NewtonAnalytic W) (Z : NewtonAnalytic V),
      newtonMean hW Y = 0 ∧
      newtonCohomology W α Y = ψ SR.slowv ∧
      newtonMean hV Z = 0 ∧
      (let TW := BW.reduceTangent (newtonMean hW) SW 0 Y
       let pq := directionq (mapSlow φ SW) (mapTangent φ TW) (φ Y) Z
       newtonCohomology V α Z = φ TW.tangentq ∧ newtonMean hV pq.2.1 = 1 ∧
       newtonDirectionSize (pq-newtonPureSlow V) ≤
         fixedFreeDirectionCost (3/2) (1+4/ε) (newtonGapCost R W p γ*fixedSlowAngularCost ε)
           (4/ε) (newtonGapCost W V p γ)*δ) := by
  let hW := hV.trans hVW
  let hR := hW.trans hWR
  let ψ := newtonRestrict hWR.le
  let φ := newtonRestrict hVW.le
  let SR := B.reduceSlow (newtonMean hR) x0 xm xv
  let BW := B.map ψ
  let SW := mapSlow ψ SR
  let C := newtonGapCost R W p γ
  let Q := newtonGapCost W V p γ
  obtain ⟨hSlow,hMv,hFastv,hDatum⟩ := slow_angular_response_small hR hε hδ hδ₁ hδ₂ B hB Λ x0 xm xv hΛ hxm hxv
  have hNZ : newtonMean hR (B.slowColumnM xm) ≠ 0 := norm_pos_iff.mp ((half_pos hε).trans_le hSlow)
  have hDatumMean := (B.reduceSlow_mean (newtonMean hR) x0 xm xv hNZ).2
  have hC : 0 ≤ C := by unfold C newtonGapCost newtonCohomologyLossConstant; have hh := sub_pos.mpr hWR; positivity
  have hQ : 0 ≤ Q := by unfold Q newtonGapCost newtonCohomologyLossConstant; have hh := sub_pos.mpr hVW; positivity
  obtain ⟨Y,hYMean,hYEq,hYB⟩ := newton_cohomology_of_budget hW hWR hRS hγ hα hp le_rfl SR.slowv hDatumMean
  have htv : ‖(BW.tv-1).val‖ ≤ δ := by
    have hh := newtonRestrict_val_norm_le hWR.le (B.tv-1)
    rw [map_sub,map_one] at hh
    exact hh.trans hB.tv
  have hU : ‖BW.U.val‖ ≤ δ := (newtonRestrict_val_norm_le _ _).trans hB.U
  have hT : ‖BW.T.val‖ ≤ δ := (newtonRestrict_val_norm_le _ _).trans hB.T
  have htm : ‖BW.tm.val‖ ≤ δ := (newtonRestrict_val_norm_le _ _).trans hB.tm
  have hFv : ‖SW.fastv.val‖ ≤ (1+4/ε)*δ := (newtonRestrict_val_norm_le _ _).trans hFastv
  have hY : ‖Y.val‖ ≤ (C*fixedSlowAngularCost ε)*δ :=
    (hYB.trans (mul_le_mul_of_nonneg_left hDatum hC)).trans_eq (by ring)
  have hM : ‖SW.mv‖ ≤ (4/ε)*δ := hMv
  have hF₀ : 0 ≤ (1+4/ε) := by positivity
  have hY₀ : 0 ≤ C*fixedSlowAngularCost ε := by unfold fixedSlowAngularCost; positivity
  have hM₀ : 0 ≤ 4/ε := by positivity
  have hclose : ‖(BW.tv-1).val‖ + ‖BW.U.val‖*‖SW.fastv.val‖ +
      ‖BW.T.val‖*‖Y.val‖ + ‖SW.mv‖*‖BW.tm.val‖ ≤ 1/2 := by
    have hh := add_le_add (add_le_add (add_le_add htv
      (mul_le_mul hU hFv (norm_nonneg _) hδ)) (mul_le_mul hT hY (norm_nonneg _) hδ))
      (mul_le_mul hM htm (norm_nonneg _) (by positivity))
    have hh' : δ + δ*((1+4/ε)*δ) + δ*((C*fixedSlowAngularCost ε)*δ) + (4/ε*δ)*δ ≤
      fixedTangentPivotCost ε C*δ := by
      unfold fixedTangentPivotCost
      have hδsq : δ^2 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right hδ₁ hδ]
      nlinarith [mul_le_mul_of_nonneg_left hδsq hF₀, mul_le_mul_of_nonneg_left hδsq hY₀,
        mul_le_mul_of_nonneg_left hδsq hM₀]
    exact hh.trans (hh'.trans hSmall)
  let c := BW.tangentColumn SW Y
  have hPivot := analytic_tangent_pivot_bound hW BW SW Y hclose
  have hCol : ‖c.val‖ ≤ 3/2 := by
    have hsm : ‖(SW.mv • BW.tm).val‖ ≤ ‖SW.mv‖ * ‖BW.tm.val‖ := norm_smul_le _ _
    have he : (c-1).val =
        (BW.tv-1).val + BW.U.val*SW.fastv.val + BW.T.val*Y.val + SW.mv • BW.tm.val := by
      change _ = _
      simp only [c,tangentColumn,Subalgebra.coe_mul,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_smul]
      abel
    have hn : ‖(c-1).val‖ ≤ 1/2 := by
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _)))
          (norm_mul_le _ _))) hsm).trans hclose)
    have hc := norm_sub_norm_le c.val (1:StripFunction W)
    have h1 := newtonBudget_one (s:=W)
    change ‖(1:StripFunction W)‖ ≤ 1 at h1
    change ‖c.val‖ - ‖(1:StripFunction W)‖ ≤ ‖(c-1).val‖ at hc
    linarith
  let TW := BW.reduceTangent (newtonMean hW) SW 0 Y
  have hMeanZ : newtonMean hW TW.tangentq = 0 :=
    (BW.reduceTangent_mean _ SW 0 Y (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hPivot))).2
  obtain ⟨Z,hZMean,hZEq,hZB⟩ := newton_cohomology_of_budget hV hVW hSV hγ hα hp le_rfl TW.tangentq hMeanZ
  let BV := BW.map φ
  let SV := mapSlow φ SW
  let TV := BV.reduceTangent (newtonMean hV) SV 0 (φ Y)
  have hTV : TV = mapTangent φ TW := by
    have he := map_tangent_reduction φ BW (newtonMean hW) (newtonMean hV)
      (fun a => newtonRestrict_mean hVW.le hV hW a) SW (0:NewtonAnalytic W) Y
    rw [map_zero] at he
    exact he
  have hcv : BV.tangentColumn SV (φ Y) = φ c := by simp [BV,SV,c,tangentColumn,mapSlow,map]
  have hZB' : ‖Z.val‖ ≤ Q*(1+2*(3/2:ℝ))*δ := by
    have hq : ‖TW.tangentq.val‖ ≤ (1+2*(3/2:ℝ))*δ := by
      change ‖-(BW.T+TW.vq • c).val‖ ≤ _
      rw [norm_neg]
      have hvq := tangent_free_parameter_small hW BW SW 0 Y hT hPivot
      exact (norm_add_le _ _).trans ((add_le_add hT ((norm_smul_le _ _).trans
        (mul_le_mul hvq hCol (norm_nonneg _) (by positivity)))).trans_eq (by ring))
    exact (hZB.trans (mul_le_mul_of_nonneg_left hq hQ)).trans_eq (by ring)
  have hPivotV : (1/2:ℝ) ≤ ‖newtonMean hV (BV.tangentColumn SV (φ Y))‖ := by
    rw [hcv,newtonRestrict_mean]
    exact hPivot
  have hColV : ‖(BV.tangentColumn SV (φ Y)).val‖ ≤ 3/2 := by
    rw [hcv]; exact (newtonRestrict_val_norm_le _ _).trans hCol
  have hResult := fixed_free_direction_close hV hδ hδ₁ hQ hF₀ hY₀ hM₀
    BV SV 0 (φ Y) Z ((newtonRestrict_val_norm_le _ _).trans hT) hColV hPivotV
    ((newtonRestrict_val_norm_le _ _).trans hFv) ((newtonRestrict_val_norm_le _ _).trans hY)
    hM (show newtonMean hV (φ Y)=0 from hYMean) hZB'
  change newtonMean hV (directionq SV TV (φ Y) Z).2.1 = 1 ∧
    newtonDirectionSize (directionq SV TV (φ Y) Z-newtonPureSlow V) ≤ _ at hResult
  rw [hTV] at hResult
  exact ⟨Y,Z,hYMean,hYEq,hZMean,hZEq,hResult.1,hResult.2⟩

#print axioms fixed_interior_free_witness

end
end CoupledNewtonData
end BasinCrisis
