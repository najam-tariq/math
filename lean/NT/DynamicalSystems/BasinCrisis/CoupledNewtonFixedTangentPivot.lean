import NT.DynamicalSystems.BasinCrisis.CoupledNewtonPivotBounds
import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyUniqueness
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonBudget

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Closeness to the relevant reference coefficient columns; no
assumption that any retained shear vanishes. -/
structure NearFirstTwoPivots {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s)) (ε δ : ℝ) : Prop where
  D : ‖B.D.val‖ ≤ δ
  U : ‖B.U.val‖ ≤ δ
  T : ‖B.T.val‖ ≤ δ
  fm : ‖B.fm.val‖ ≤ δ
  fv : ‖B.fv.val‖ ≤ δ
  sm : ‖(B.sm + (ε:ℂ) • (1:NewtonAnalytic s)).val‖ ≤ δ
  sv : ‖B.sv.val‖ ≤ δ
  tm : ‖B.tm.val‖ ≤ δ
  tv : ‖(B.tv-1).val‖ ≤ δ

def fixedSlowAngularCost (ε : ℝ) : ℝ := 2+(4/ε)*(ε+2)

def fixedTangentPivotCost (ε Q : ℝ) : ℝ :=
  1+(1+4/ε)+Q*fixedSlowAngularCost ε+4/ε

private theorem norm_affine_product {s : ℝ} {x y : NewtonAnalytic s} {a b : ℝ}
    (ha : ‖x.val‖ ≤ a) (hb : ‖y.val‖ ≤ b) : ‖(x*y).val‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem norm_affine_smul {s : ℝ} {x : ℂ} {y : NewtonAnalytic s} {a b : ℝ}
    (ha : ‖x‖ ≤ a) (hb : ‖y.val‖ ≤ b) : ‖(x • y).val‖ ≤ a*b :=
  (norm_smul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Quantify the angular fast/slow response from the actual retained
columns at the old frame, before the cohomology solve. -/
theorem slow_angular_response_small {R α ε δ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : 4*δ ≤ ε)
    (B : CoupledNewtonData (NewtonAnalytic R)) (hB : NearFirstTwoPivots B ε δ)
    (Λ x0 xm xv : NewtonAnalytic R) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxm : newtonFast α Λ xm = -B.fm) (hxv : newtonFast α Λ xv = -B.fv) :
    let S := B.reduceSlow (newtonMean hR) x0 xm xv
    ε/2 ≤ ‖newtonMean hR (B.slowColumnM xm)‖ ∧
    ‖S.mv‖ ≤ (4/ε)*δ ∧ ‖S.fastv.val‖ ≤ (1+4/ε)*δ ∧ ‖S.slowv.val‖ ≤ fixedSlowAngularCost ε*δ := by
  let S := B.reduceSlow (newtonMean hR) x0 xm xv
  let m := newtonMean hR
  let a := B.slowColumnM xm
  let b := B.slowColumnV xv
  have hδsq : δ^2 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right hδ₁ hδ]
  have hsmall : ‖(B.sm + (ε:ℂ) • (1:NewtonAnalytic R)).val‖ + ‖B.D.val‖*((2/3)*‖B.fm.val‖) ≤ ε/2 := by
    have hf : (2/3)*‖B.fm.val‖ ≤ δ :=
      ((mul_le_mul_of_nonneg_left hB.fm (by norm_num : (0:ℝ) ≤ 2/3))).trans (by linarith)
    have hh := add_le_add hB.sm (mul_le_mul hB.D hf (by positivity) hδ)
    nlinarith
  have hp : ε/2 ≤ ‖m a‖ := analytic_slow_pivot_bound hR hε B Λ xm hΛ hxm hsmall
  have hmb := newtonFast_solution_bound hΛ hxm
  have hvb := newtonFast_solution_bound hΛ hxv
  change ‖xm.val‖ ≤ (2/3)*‖-B.fm.val‖ at hmb
  change ‖xv.val‖ ≤ (2/3)*‖-B.fv.val‖ at hvb
  rw [norm_neg] at hmb hvb
  have hmδ : ‖xm.val‖ ≤ δ := hmb.trans
    ((mul_le_mul_of_nonneg_left hB.fm (by norm_num : (0:ℝ)≤2/3)).trans (by linarith))
  have hvδ : ‖xv.val‖ ≤ δ := hvb.trans
    ((mul_le_mul_of_nonneg_left hB.fv (by norm_num : (0:ℝ)≤2/3)).trans (by linarith))
  have hbδ : ‖b.val‖ ≤ 2*δ := by
    apply (norm_add_le B.sv.val (B.D*xv).val).trans
    have hh := add_le_add hB.sv (norm_affine_product hB.D hvδ)
    nlinarith
  have hmv : ‖S.mv‖ ≤ (4/ε)*δ := by
    change ‖-m b / m a‖ ≤ _
    rw [norm_div, norm_neg]
    calc
      _ ≤ ‖m b‖ / (ε/2) := div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hε) hp
      _ ≤ (2*δ)/(ε/2) := div_le_div_of_nonneg_right ((newtonMean_norm_le hR b).trans hbδ) (half_pos hε).le
      _ = _ := by ring
  have hSm : ‖B.sm.val‖ ≤ ε+δ := by
    let r := ((ε:ℂ) • (1:NewtonAnalytic R)).val
    have hr : ‖r‖ ≤ ε := by
      have hh : ‖(ε:ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact (norm_smul_le (ε:ℂ) (1:NewtonAnalytic R).val).trans
        (by rw [hh]; simpa using mul_le_mul_of_nonneg_left (newtonBudget_one (s:=R)) hε.le)
    have he : B.sm.val = (B.sm.val+r)-r := by abel
    calc
      _ = ‖(B.sm.val+r)-r‖ := congrArg norm he
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hB.sm hr).trans_eq (add_comm _ _))
  have ha : ‖a.val‖ ≤ ε+2 := by
    apply (norm_add_le B.sm.val (B.D*xm).val).trans
    have hh := add_le_add hSm (norm_affine_product hB.D hmδ)
    nlinarith
  refine ⟨hp,hmv,?_,?_⟩
  · change ‖(xv+S.mv • xm).val‖ ≤ _
    have hh := add_le_add hvδ (norm_affine_smul hmv hmδ)
    have hω := mul_le_mul_of_nonneg_left hδsq (div_nonneg (by norm_num : (0:ℝ)≤4) hε.le)
    exact (norm_add_le _ _).trans (hh.trans (by nlinarith))
  · change ‖-(b+S.mv • a).val‖ ≤ _
    rw [norm_neg]
    exact (norm_add_le _ _).trans
      ((add_le_add hbδ (norm_affine_smul hmv ha)).trans_eq (by unfold fixedSlowAngularCost; ring))

set_option maxHeartbeats 1800000 in
/-- Prove the tangent pivot on a fixed interior strip and transfer
that exact mean to any smaller strip. The active Newton strip loss
does not enter the smallness condition. -/
theorem fixed_interior_tangent_pivot {R W S α γ τ ε δ : ℝ}
    (hS : 0 < S) (hSW : S ≤ W) (hWR : W < R) (hgap : R-W ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : 4*δ ≤ ε)
    (B : CoupledNewtonData (NewtonAnalytic R)) (hB : NearFirstTwoPivots B ε δ)
    (Λ x0 xm xv : NewtonAnalytic R) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxm : newtonFast α Λ xm = -B.fm) (hxv : newtonFast α Λ xv = -B.fv)
    (hSmall : fixedTangentPivotCost ε (newtonGapCost R W p γ)*δ ≤ 1/2)
    (yv : NewtonAnalytic S) :
    let hSR := hSW.trans hWR.le
    let UR := B.reduceSlow (newtonMean ((hS.trans_le hSW).trans hWR)) x0 xm xv
    newtonMean hS yv = 0 →
    newtonCohomology S α yv = newtonRestrict hSR UR.slowv →
    (1/2:ℝ) ≤ ‖newtonMean hS ((B.map (newtonRestrict hSR)).tangentColumn
      (mapSlow (newtonRestrict hSR) UR) yv)‖ := by
  let hW : 0 < W := hS.trans_le hSW
  let hR : 0 < R := hW.trans hWR
  let hSR := hSW.trans hWR.le
  let UR := B.reduceSlow (newtonMean hR) x0 xm xv
  let ψ := newtonRestrict hWR.le
  let φ := newtonRestrict hSW
  let BW := B.map ψ
  let UW := mapSlow ψ UR
  dsimp only
  intro hyMean hyEq
  obtain ⟨hSlow,hMv,hFastv,hDatum⟩ := slow_angular_response_small hR hε hδ hδ₁ hδ₂ B hB Λ x0 xm xv hΛ hxm hxv
  have hNZ : newtonMean hR (B.slowColumnM xm) ≠ 0 := norm_pos_iff.mp ((half_pos hε).trans_le hSlow)
  have hDatumMean := (B.reduceSlow_mean (newtonMean hR) x0 xm xv hNZ).2
  let C := newtonGapCost R W p γ
  have hC : 0 ≤ C := by unfold C newtonGapCost newtonCohomologyLossConstant; have hh := sub_pos.mpr hWR; positivity
  obtain ⟨Y,hYMean,hYEq,hYB⟩ := newton_cohomology_of_budget hW hWR hgap hγ hα hp le_rfl UR.slowv hDatumMean
  have hyv : yv = φ Y := by
    apply newton_normalized_response_restrict hS hSW hγ hα
    · rw [hYEq]
      exact hyEq
    · rw [hYMean]
      exact hyMean
  have htv : ‖(BW.tv-1).val‖ ≤ δ := by
    have hh := newtonRestrict_val_norm_le hWR.le (B.tv-1)
    rw [map_sub, map_one] at hh
    exact hh.trans hB.tv
  have hU : ‖BW.U.val‖ ≤ δ := (newtonRestrict_val_norm_le _ _).trans hB.U
  have hT : ‖BW.T.val‖ ≤ δ := (newtonRestrict_val_norm_le _ _).trans hB.T
  have htm : ‖BW.tm.val‖ ≤ δ := (newtonRestrict_val_norm_le _ _).trans hB.tm
  have hFv : ‖UW.fastv.val‖ ≤ (1+4/ε)*δ := (newtonRestrict_val_norm_le _ _).trans hFastv
  have hY : ‖Y.val‖ ≤ (C*fixedSlowAngularCost ε)*δ :=
    (hYB.trans (mul_le_mul_of_nonneg_left hDatum hC)).trans_eq (by ring)
  have hM : ‖UW.mv‖ ≤ (4/ε)*δ := hMv
  have hclose : ‖(BW.tv-1).val‖ + ‖BW.U.val‖*‖UW.fastv.val‖ +
      ‖BW.T.val‖*‖Y.val‖ + ‖UW.mv‖*‖BW.tm.val‖ ≤ 1/2 := by
    have hh := add_le_add (add_le_add (add_le_add htv
      (mul_le_mul hU hFv (norm_nonneg _) hδ)) (mul_le_mul hT hY (norm_nonneg _) hδ))
      (mul_le_mul hM htm (norm_nonneg _) (by positivity))
    have hh' : δ + δ*((1+4/ε)*δ) + δ*((C*fixedSlowAngularCost ε)*δ) + (4/ε*δ)*δ ≤
      fixedTangentPivotCost ε C*δ := by
      unfold fixedTangentPivotCost
      have hδsq : δ^2 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right hδ₁ hδ]
      have hF : 0 ≤ (1+4/ε) := by positivity
      have hY₀ : 0 ≤ C*fixedSlowAngularCost ε := by unfold fixedSlowAngularCost; positivity
      have hM₀ : 0 ≤ 4/ε := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hδsq hF, mul_le_mul_of_nonneg_left hδsq hY₀,
        mul_le_mul_of_nonneg_left hδsq hM₀]
    exact hh.trans (hh'.trans hSmall)
  have hPivot := analytic_tangent_pivot_bound hW BW UW Y hclose
  have hColumn : (B.map (newtonRestrict hSR)).tangentColumn (mapSlow (newtonRestrict hSR) UR) (φ Y) =
      φ (BW.tangentColumn UW Y) := by
    simp only [tangentColumn, map_mul, map_add, map_smul]
    rfl
  change (1/2:ℝ) ≤ ‖newtonMean hS ((B.map (newtonRestrict hSR)).tangentColumn
    (mapSlow (newtonRestrict hSR) UR) yv)‖
  rw [hyv,hColumn,newtonRestrict_mean]
  exact hPivot

#print axioms slow_angular_response_small
#print axioms fixed_interior_tangent_pivot

end
end CoupledNewtonData
end BasinCrisis
