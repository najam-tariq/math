import NT.DynamicalSystems.BasinCrisis.SmoothExpandingSheetRoot
import NT.DynamicalSystems.BasinCrisis.SheetSecondChain

namespace BasinCrisis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth2_diff {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F→G} (h : ContDiff ℝ 2 f) :
    Differentiable ℝ f := h.differentiable (by norm_num)

theorem sheet_graph_fderiv_apply {q : E→ℝ} (hq : DifferentiableAt ℝ q x)
    (v : E) :
    fderiv ℝ (fun z => (z,q z)) x v = (v,fderiv ℝ q x v) := by
  have h := ((hasFDerivAt_id x).prodMk hq.hasFDerivAt).fderiv
  simpa only [id_eq,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply] using
    congrArg (fun L : E →L[ℝ] E×ℝ => L v) h

private theorem sheet_graph_second_apply {q : E→ℝ} (hq : ContDiff ℝ 2 q) (x u v : E) :
    sheetSecond (fun z => (z,q z)) x u v = (0,sheetSecond q x u v) := by
  let T := fun z : E => (z,q z)
  have hT : ContDiff ℝ 2 T := contDiff_id.prodMk hq
  have hQ' := (hq.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hT' := (hT.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hqv : HasFDerivAt (fun z => (fderiv ℝ q z) v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (sheetSecond q x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (hQ' x).hasFDerivAt
  have ha : HasFDerivAt (fun z => (v,(fderiv ℝ q z) v))
      (ContinuousLinearMap.prod (0:E →L[ℝ] E) ((ContinuousLinearMap.apply ℝ ℝ v).comp (sheetSecond q x))) x :=
    (hasFDerivAt_const v x).prodMk hqv
  have hb : HasFDerivAt (fun z => (fderiv ℝ T z) v)
      ((ContinuousLinearMap.apply ℝ (E×ℝ) v).comp (sheetSecond T x)) x :=
    (ContinuousLinearMap.apply ℝ (E×ℝ) v).hasFDerivAt.comp x (hT' x).hasFDerivAt
  have he : (fun z => (fderiv ℝ T z) v) = fun z => (v,(fderiv ℝ q z) v) :=
    funext fun z => sheet_graph_fderiv_apply ((smooth2_diff hq) z) v
  rw [he] at hb
  exact congrArg (fun L : E →L[ℝ] E × ℝ => L u) (hb.unique ha)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The exact second derivative of the selected inverse graph
transform. The old sheet curvature appears only in the quadratic
pullback by the center derivative. -/
theorem inverse_sheet_second_identity
    (X : E×ℝ→ℝ) (Y : E×ℝ→E) (g q : E→ℝ) (k : ℝ)
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hg : ContDiff ℝ 2 g) (hq : ContDiff ℝ 2 q)
    (hEq : ∀ z, X (z,q z)-k-g (Y (z,q z))=0) (z u v : E) :
    let p := (z,q z)
    let Du := (u,fderiv ℝ q z u)
    let Dv := (v,fderiv ℝ q z v)
    let slope := fderiv ℝ X p (0,1) - fderiv ℝ g (Y p) (fderiv ℝ Y p (0,1))
    slope*sheetSecond q z u v =
      sheetSecond g (Y p) (fderiv ℝ Y p Du) (fderiv ℝ Y p Dv) +
        fderiv ℝ g (Y p) (sheetSecond Y p Du Dv) - sheetSecond X p Du Dv := by
  intro p Du Dv slope
  let T := fun z : E => (z,q z)
  let R := g∘Y
  have hT : ContDiff ℝ 2 T := contDiff_id.prodMk hq
  have hR : ContDiff ℝ 2 R := hg.comp hY
  have e : X∘T = fun z => (R∘T) z+k := by
    funext z
    have h := hEq z
    change X (z,q z) = g (Y (z,q z))+k
    linarith
  have hEq₂ : sheetSecond (X∘T) z u v = sheetSecond (R∘T) z u v := by
    rw [e]
    unfold sheetSecond
    have he : fderiv ℝ (fun z => (R∘T) z+k) = fderiv ℝ (R∘T) :=
      funext fun z => fderiv_add_const k
    rw [he]
  rw [sheet_second_chain X T hX hT,sheet_second_chain R T hR hT,
    sheet_graph_fderiv_apply ((smooth2_diff hq) z) u,
    sheet_graph_fderiv_apply ((smooth2_diff hq) z) v,sheet_graph_second_apply hq z u v] at hEq₂
  change sheetSecond X p Du Dv+fderiv ℝ X p (0,sheetSecond q z u v) =
    sheetSecond R p Du Dv+fderiv ℝ R p (0,sheetSecond q z u v) at hEq₂
  rw [sheet_second_chain g Y hg hY] at hEq₂
  have hRfirst : fderiv ℝ R p = (fderiv ℝ g (Y p)).comp (fderiv ℝ Y p) :=
    fderiv_comp p ((smooth2_diff hg) (Y p)) ((smooth2_diff hY) p)
  rw [hRfirst] at hEq₂
  let d := sheetSecond q z u v
  have eD : ((0,d):E×ℝ) = d • ((0,1):E×ℝ) := by simp [Prod.smul_mk]
  change sheetSecond X p Du Dv+fderiv ℝ X p (0,d) = _+
    ((fderiv ℝ g (Y p)).comp (fderiv ℝ Y p)) (0,d) at hEq₂
  rw [eD,map_smul,map_smul] at hEq₂
  change slope*d = _
  dsimp only [slope]
  change sheetSecond X p Du Dv+d*fderiv ℝ X p (0,1) = _+
    d*(fderiv ℝ g (Y p) (fderiv ℝ Y p (0,1))) at hEq₂
  nlinarith only [hEq₂]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Quantitative one-step curvature bound with a linear coefficient
on the preceding sheet's curvature. No power of that unknown
curvature is used to pay for the transform. -/
theorem inverse_sheet_second_bound
    (X : E×ℝ→ℝ) (Y : E×ℝ→E) (g q : E→ℝ) (k : ℝ)
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hg : ContDiff ℝ 2 g) (hq : ContDiff ℝ 2 q)
    (hEq : ∀ z, X (z,q z)-k-g (Y (z,q z))=0)
    (z : E) {p₀ B C₀ C₁ C₂ C₃ : ℝ}
    (hp₀ : 0 < p₀)
    (hslope : p₀ ≤ fderiv ℝ X (z,q z) (0,1)-
      fderiv ℝ g (Y (z,q z)) (fderiv ℝ Y (z,q z) (0,1)))
    (hQ : ‖fderiv ℝ q z‖ ≤ 1) (hB : ‖fderiv ℝ Y (z,q z)‖ ≤ B)
    (h₀ : ‖sheetSecond X (z,q z)‖ ≤ C₀) (h₁ : ‖sheetSecond Y (z,q z)‖ ≤ C₁)
    (h₂ : ‖fderiv ℝ g (Y (z,q z))‖ ≤ C₂) (h₃ : ‖sheetSecond g (Y (z,q z))‖ ≤ C₃) :
    ‖sheetSecond q z‖ ≤ (C₀+C₂*C₁+B^2*C₃)/p₀ := by
  let p := (z,q z)
  let Dy := fderiv ℝ Y p
  let lam := fderiv ℝ X p (0,1)-fderiv ℝ g (Y p) (Dy (0,1))
  let C := (C₀+C₂*C₁+B^2*C₃)/p₀
  have hB₀ := (norm_nonneg _).trans hB
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (sheetSecond X p)).trans h₀
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (sheetSecond Y p)).trans h₁
  have hC₂ := (norm_nonneg _).trans h₂
  have hC₃ : 0 ≤ C₃ := (norm_nonneg (sheetSecond g (Y p))).trans h₃
  have hC : 0 ≤ C := by unfold C; positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro u hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  let gu := (u,fderiv ℝ q z u)
  let gv := (v,fderiv ℝ q z v)
  have hG (x : E) (hx : ‖x‖ = 1) : ‖((x,fderiv ℝ q z x):E×ℝ)‖ ≤ 1 := by
    rw [Prod.norm_def,hx]
    exact max_le le_rfl (((fderiv ℝ q z).le_opNorm x).trans
      (by rw [hx,mul_one]; exact hQ))
  have hyu : ‖Dy gu‖ ≤ B := (Dy.le_opNorm gu).trans
    ((mul_le_mul hB (hG u hu) (norm_nonneg _) hB₀).trans_eq (by ring))
  have hyv : ‖Dy gv‖ ≤ B := (Dy.le_opNorm gv).trans
    ((mul_le_mul hB (hG v hv) (norm_nonneg _) hB₀).trans_eq (by ring))
  have ha : ‖sheetSecond g (Y p) (Dy gu) (Dy gv)‖ ≤ C₃*B*B :=
    (sheet_second_apply_bound g (Y p) (Dy gu) (Dy gv)).trans
      (mul_le_mul (mul_le_mul h₃ hyu (norm_nonneg _) hC₃) hyv (norm_nonneg _) (mul_nonneg hC₃ hB₀))
  have hb : ‖sheetSecond Y p gu gv‖ ≤ C₁ :=
    (sheet_second_apply_bound Y p gu gv).trans
      ((mul_le_mul (mul_le_mul h₁ (hG u hu) (norm_nonneg _) hC₁) (hG v hv)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hc : ‖sheetSecond X p gu gv‖ ≤ C₀ :=
    (sheet_second_apply_bound X p gu gv).trans
      ((mul_le_mul (mul_le_mul h₀ (hG u hu) (norm_nonneg _) hC₀) (hG v hv)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hd : ‖fderiv ℝ g (Y p) (sheetSecond Y p gu gv)‖ ≤ C₂*C₁ :=
    ((fderiv ℝ g (Y p)).le_opNorm _).trans (mul_le_mul h₂ hb (norm_nonneg _) hC₂)
  have he := inverse_sheet_second_identity X Y g q k hX hY hg hq hEq z u v
  dsimp only at he
  change lam*sheetSecond q z u v =
    sheetSecond g (Y p) (Dy gu) (Dy gv)+fderiv ℝ g (Y p) (sheetSecond Y p gu gv)-sheetSecond X p gu gv at he
  have hm : lam*‖sheetSecond q z u v‖ ≤ C₀+C₂*C₁+B^2*C₃ := by
    have hp : 0 ≤ lam := hp₀.le.trans hslope
    have h := congrArg (fun t : ℝ => ‖t‖) he
    dsimp only at h
    rw [norm_mul,Real.norm_of_nonneg hp] at h
    rw [h]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hd)) hc)).trans_eq (by ring)
  have H := (mul_le_mul_of_nonneg_right hslope (norm_nonneg (sheetSecond q z u v))).trans hm
  exact (le_div_iff₀ hp₀).2 (by simpa only [mul_comm ‖sheetSecond q z u v‖ p₀] using H)

#print axioms inverse_sheet_second_identity
#print axioms inverse_sheet_second_bound

end
end BasinCrisis
