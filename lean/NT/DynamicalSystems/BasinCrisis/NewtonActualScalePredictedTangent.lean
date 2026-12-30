import NT.DynamicalSystems.BasinCrisis.NewtonActualScalePredictedColumns

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem tangent_budget_div {x W S T K : ℝ} (h : S < T)
    (hx : x ≤ W) (hW : 0 ≤ W) (hg : 1/((T-S)/2) ≤ K) :
    x/((T-S)/2) ≤ K*W := by
  have h₀ := (half_pos (sub_pos.mpr h)).le
  exact (div_le_div_of_nonneg_right hx h₀).trans (by
    rw [show W/((T-S)/2)=1/((T-S)/2)*W by ring]
    exact mul_le_mul_of_nonneg_right hg hW)

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 2400 in
/-- The predicted shifted tangents of the actual scale data can be
differentiated on the refined direction strip, without adding back
a difference of independently chosen tangent approximations. -/
theorem literal_witnessed_scale_tangent_pair
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ E d K t m : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hm : m < t) (hUm : newtonFiveWork s w i 4 < m)
    (hK : 2 ≤ K) (he : 0 ≤ e) (hE : 0 ≤ E) (hd : 0 ≤ d) (hSep : |α-β| ≤ d)
    (htm : 1/((t-m)/2) ≤ K) (hmU : 1/((m-newtonFiveWork s w i 4)/2) ≤ K)
    (hX : newtonPhysicalVariationSize (P.refinedPhysical ht) ≤ K^49*e)
    (hY : newtonPhysicalVariationSize (Q.refinedPhysical ht) ≤ K^49*e)
    (hDiff : newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤ K^134*(E+e*d)) :
    let a := P.residualLog.deltaTangent P.residualWidth P.p
    let b := Q.residualLog.deltaTangent Q.residualWidth Q.p
    newtonVectorSup a ≤ K^50*e ∧ newtonVectorSup b ≤ K^50*e ∧
      newtonVectorSup (a-b) ≤ K^136*(E+e*d) := by
  intro a b
  let U := newtonFiveWork s w i 4
  let g := E+e*d
  let hU := hUm.trans hm
  let hT := ht.trans P.directionWidth
  let hT' := ht.trans Q.directionWidth
  let I := X.old.logInputs hT (P.residualWidth.le.trans P.directionWidth)
  let J := Y.old.logInputs hT' (Q.residualWidth.le.trans Q.directionWidth)
  let p := newtonDirectionRestrict ht P.p
  let q := newtonDirectionRestrict ht Q.p
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hM : 0 ≤ K^49*e := mul_nonneg (pow_nonneg hK₀ 49) he
  have hg : 0 ≤ g := add_nonneg hE (mul_nonneg he hd)
  have hG : 0 ≤ K^134*g := mul_nonneg (pow_nonneg hK₀ 134) hg
  have hGap : 1/((t-U)/2) ≤ K :=
    (one_div_le_one_div_of_le (half_pos (sub_pos.mpr hm)) (by linarith)).trans htm
  have hPX : newtonVectorSup (I.embed p) ≤ K^49*e := (le_max_left _ _).trans hX
  have hQY : newtonVectorSup (J.embed q) ≤ K^49*e := (le_max_left _ _).trans hY
  have hPQ : newtonVectorSup (I.embed p-J.embed q) ≤ K^134*g := (le_max_left _ _).trans hDiff
  have hx : newtonVectorSup (I.deltaTangent hU p) ≤ K^50*e :=
    ((newtonTangentDirection_sup hU α (I.embed p)).trans
      (tangent_budget_div hU hPX hM hGap)).trans_eq (by ring)
  have hy : newtonVectorSup (J.deltaTangent hU q) ≤ K^50*e :=
    ((newtonTangentDirection_sup hU β (J.embed q)).trans
      (tangent_budget_div hU hQY hM hGap)).trans_eq (by ring)
  have h₁ : newtonVectorSup (I.embed p-J.embed q)/((t-U)/2) ≤ K^135*g :=
    (tangent_budget_div hU hPQ hG hGap).trans_eq (by ring)
  have h₂ : (newtonVectorSup (J.embed q)/((t-m)/2)/((m-U)/2))*|α-β| ≤ K^135*g := by
    have he₁ := tangent_budget_div hm hQY hM htm
    have he₂ := tangent_budget_div hUm he₁ (mul_nonneg hK₀ hM) hmU
    calc
      _ ≤ (K*(K*(K^49*e)))*d := mul_le_mul he₂ hSep (abs_nonneg _) (mul_nonneg hK₀ (mul_nonneg hK₀ hM))
      _ = K^51*(e*d) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK₁ (by decide)) (le_add_of_nonneg_left hE)
        (mul_nonneg he hd) (pow_nonneg hK₀ _)
  have hMix₀ := newton_predicted_tangent_rotation_variation (α:=α) (β:=β) hm hUm (I.embed p) (J.embed q)
  have hMix : newtonVectorSup (I.deltaTangent hU p-J.deltaTangent hU q) ≤ K^136*g := by
    apply hMix₀.trans
    calc
      _ ≤ K^135*g+K^135*g := add_le_add h₁ h₂
      _ = 2*(K^135*g) := by ring
      _ ≤ K*(K^135*g) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 135) hg)
      _ = _ := by ring
  have hR := P.scale_prediction_refined ht hU
  have hS := Q.scale_prediction_refined ht hU
  dsimp only at hR hS
  have hA := le_trans (congrArg newtonVectorSup hR.1).ge hx
  have hB := le_trans (congrArg newtonVectorSup hS.1).ge hy
  have hd' := congrArg₂ (fun v w : NewtonAnalyticVector U => newtonVectorSup (v-w)) hR.1 hS.1
  have hC := le_trans hd'.ge hMix
  with_reducible exact ⟨hA,hB,hC⟩

#print axioms literal_witnessed_scale_tangent_pair

end
end CoupledNewtonData
end BasinCrisis
