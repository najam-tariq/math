import NT.Geometry.VisualDensity.Model

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace GromovVisual
noncomputable section

theorem density_two_sheets {b L : ℝ} {w : Vec} {μ : Measure Vec}
    (hw : w ∈ H3) (hplane : w ∉ plane (N 0))
    (hM : MeasurableSet (mirrorCat b L))
    (h1 : LocalDensity μ (catenoid b) w 1) (h2 : LocalDensity μ (mirrorCat b L) w 1)
    (hzero : ∀ᶠ R : ℝ in 𝓝[>] 0, μ (catenoid b ∩ mirrorCat b L ∩ hball w R)=0)
    (hfinite : ∀ᶠ R : ℝ in 𝓝[>] 0,
       μ (catenoid b ∩ hball w R) ≠ ∞ ∧ μ (mirrorCat b L ∩ hball w R) ≠ ∞) :
    LocalDensity μ (W b L) w 2 := by
  have hsmall := plane_excluded_small_ball hplane hw
  have hpair : (fun R => densRatio μ (catenoid b) w R + densRatio μ (mirrorCat b L) w R)
      =ᶠ[𝓝[>] (0:ℝ)] densRatio μ (W b L) w := by
    filter_upwards [hsmall,hzero,hfinite] with R he hz hfin
    have hf : (catenoid b ∩ hball w R) ∩ (mirrorCat b L ∩ hball w R) =
        catenoid b ∩ mirrorCat b L ∩ hball w R := by
      ext x; simp only [mem_inter_iff]; tauto
    have hg : W b L ∩ hball w R =
        (catenoid b ∩ hball w R) ∪ (mirrorCat b L ∩ hball w R) := by
      rw [W,Set.union_inter_distrib_right,he,Set.union_empty,Set.union_inter_distrib_right]
    simp only [densRatio,hg,
      measure_union_of_zero_inter μ (hM.inter (measurable_hball w R)) (hf ▸ hz),
      ENNReal.toReal_add hfin.1 hfin.2,add_div]
  have h := (h1.add h2).congr' hpair
  norm_num at h
  exact h

theorem future_pairing {w x : Vec} (hw : w ∈ H3) (hx : x ∈ Null) :
    0 < -dot w x := by
  let s := w 1*x 1+w 2*x 2+w 3*x 3
  let p := w 1^2+w 2^2+w 3^2
  let q := x 1^2+x 2^2+x 3^2
  have hs : s^2 ≤ p*q := by
    dsimp [s,p,q]
    nlinarith only [sq_nonneg (w 1*x 2-w 2*x 1),sq_nonneg (w 1*x 3-w 3*x 1),
      sq_nonneg (w 2*x 3-w 3*x 2)]
  have hw0 : 0 < w 0 := hw.1
  have hx0 : 0 < x 0 := hx.1
  have hwp : p = (w 0)^2-1 := by
    have h := hw.2
    simp [dot] at h
    dsimp [p]
    nlinarith only [h]
  have hxq : q = (x 0)^2 := by
    have h := hx.2
    simp [dot] at h
    dsimp [q]
    nlinarith only [h]
  have hineq : s^2 < (w 0 * x 0)^2 := by
    rw [hwp,hxq] at hs
    nlinarith only [hs,sq_pos_of_pos hx0]
  have h := lt_of_pow_lt_pow_left₀ 2 (mul_pos hw0 hx0).le hineq
  dsimp [s] at h
  simp [dot]
  linarith only [h]

theorem view_scale {w x y : Vec} (hx : 0 < -dot w x) (_hy : 0 < -dot w y)
    (h : viewDir w x = viewDir w y) :
    x = ((-dot w x)/(-dot w y)) • y := by
  unfold viewDir at h
  have h0 := add_right_cancel (show (-dot w x)⁻¹ • x + -w = (-dot w y)⁻¹ • y + -w by
    simpa only [sub_eq_add_neg] using h)
  have hr := congrArg (fun u : Vec => (-dot w x) • u) h0
  simpa only [smul_smul,mul_inv_cancel₀ hx.ne',one_smul,div_eq_mul_inv] using hr

theorem in_ideal_pos_smul_iff {x n : Vec} {c : ℝ} (hc : 0 < c) :
    c • x ∈ idealCircle n ↔ x ∈ idealCircle n := by
  change ((0 < (c • x) 0 ∧ dot (c • x) (c • x)=0) ∧ dot (c • x) n = 0) ↔
    ((0 < x 0 ∧ dot x x=0) ∧ dot x n=0)
  simp [dot_smul,dot_smul_right,Pi.smul_apply,hc.ne',mul_pos_iff_of_pos_left hc]

theorem view_disjoint {w n m : Vec}
    (hw : ∀ x ∈ Null, 0 < -dot w x) (h : Disjoint (idealCircle n) (idealCircle m)) :
    Disjoint (view w (idealCircle n)) (view w (idealCircle m)) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
  have hxx := hw x hx.1
  have hyy := hw y hy.1
  have hxy := view_scale hxx hyy hyx.symm
  have hx' : y ∈ idealCircle n := by
    rw [hxy,in_ideal_pos_smul_iff (div_pos hxx hyy)] at hx
    exact hx
  exact Set.disjoint_left.mp h hx' hy

theorem visual_union_of_disjoint (μ : Measure Vec) (w : Vec) {S T : Set Vec}
    (hm : MeasurableSet (view w T))
    (hd : Disjoint (view w S) (view w T))
    (hfS : μ (view w S) ≠ ∞) (hfT : μ (view w T) ≠ ∞) :
    Visual μ w (S ∪ T) = Visual μ w S + Visual μ w T := by
  have h := measure_union hd hm (μ := μ)
  have hu : view w (S ∪ T) = view w S ∪ view w T := image_union _ _ _
  rw [Visual,hu,h,ENNReal.toReal_add hfS hfT,add_div]
  rfl

theorem view_lt_two {b L : ℝ} {w : Vec} {μ : Measure Vec}
    (hd : 0 < 2*a b) (hL : 0 ≤ L) (hgap : 1/cosh (2*a b) < slope L)
    (hfuture : ∀ x ∈ Null, 0 < -dot w x) (hfix : dot w (E L)=0)
    (hfar : 2 < dot w (N (-(2*a b))))
    (hcircle : ∀ n, dot n n=1 → MeasurableSet (view w (idealCircle n)) ∧
       μ (view w (idealCircle n)) ≠ ∞ ∧ Visual μ w (idealCircle n) = visualRadius w n) :
    Visual μ w (V b L) < 2 := by
  let n₀ := N 0
  let n₁ := N (-(2*a b))
  let n₂ := J (E L) n₁
  have hunit₂ : dot n₂ n₂=1 := (J_preserves_dot (E_unit L) n₁ n₁).trans (N_unit _)
  obtain ⟨m₀,f₀,v₀⟩ := hcircle n₀ (N_unit 0)
  obtain ⟨m₁,f₁,v₁⟩ := hcircle n₁ (N_unit _)
  obtain ⟨m₂,f₂,v₂⟩ := hcircle n₂ hunit₂
  obtain ⟨d₀₁,d₀₂,d₁₂⟩ := ideal_disjoint hd hL hgap
  have D₀₁ := view_disjoint hfuture d₀₁
  have D₀₂ := view_disjoint hfuture d₀₂
  have D₁₂ := view_disjoint hfuture d₁₂
  have hu : view w (idealCircle n₀ ∪ idealCircle n₁) =
      view w (idealCircle n₀) ∪ view w (idealCircle n₁) := image_union _ _ _
  have hf : μ (view w (idealCircle n₀ ∪ idealCircle n₁)) ≠ ∞ :=
    hu.symm ▸ measure_union_ne_top f₀ f₁
  have hD : Disjoint (view w (idealCircle n₀ ∪ idealCircle n₁)) (view w (idealCircle n₂)) :=
    hu.symm ▸ disjoint_union_left.mpr ⟨D₀₂,D₁₂⟩
  change Visual μ w ((idealCircle n₀ ∪ idealCircle n₁) ∪ idealCircle n₂) < 2
  rw [visual_union_of_disjoint μ w m₂ hD hf f₂,visual_union_of_disjoint μ w m₁ D₀₁ f₀ f₁,
    v₀,v₁,v₂,visualRadius_reflect hfix]
  linarith only [visualRadius_le_one w n₀,visualRadius_lt_half hfar]

#print axioms density_two_sheets
#print axioms view_lt_two

end
end GromovVisual
