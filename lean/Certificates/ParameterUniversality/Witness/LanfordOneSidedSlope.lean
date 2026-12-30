import Witness.LanfordFiniteDepthSlopeCriterion
import Mathlib.Analysis.Convex.Slope

namespace FeigenbaumTangency
open Set Filter
noncomputable section

/-- An upper curvature bound alone suffices for a positive limiting
slope to persist on a bracket with a spare right margin. In particular,
one can aim for one-sided curvature instead of a two-sided Taylor remainder. -/
theorem eventually_strictMonoOn_of_oneSidedCurvature
    {H : ℕ → ℝ → ℝ} {Z : ℝ → ℝ} {l u w k M : ℝ}
    (hw : 0<w) (hk : 0<k) (hM : 0≤M)
    (hSlope : ∀ x∈Icc l (u+w), ∀ y∈Icc l (u+w), x≤y → k*(y-x)≤Z y-Z x)
    (hValue : ∀ ε>0, ∀ᶠ n in atTop, ∀ x∈Icc l (u+w), |H n x-Z x|≤ε)
    (hUpper : ∀ᶠ n in atTop, ConcaveOn ℝ (Icc l (u+w)) (fun x => H n x-M*x^2)) :
    ∀ᶠ n in atTop, StrictMonoOn (H n) (Icc l u) := by
  let δ := min w (k/(4*(M+1)))
  let ε := k*δ/8
  have hm1 : 0<M+1 := by linarith only [hM]
  have hd : 0<δ := lt_min hw (div_pos hk (mul_pos (by norm_num) hm1))
  have hdw : δ≤w := min_le_left _ _
  have hdk : M*δ≤k/4 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hm1)).1
      (show δ≤k/(4*(M+1)) from min_le_right _ _)
    nlinarith only [hh,hd]
  have he : 0<ε := div_pos (mul_pos hk hd) (by norm_num)
  have hKδ : 0<k*δ := mul_pos hk hd
  have hSub : Icc l u⊆Icc l (u+w) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right hw.le)
  filter_upwards [hValue ε he,hUpper] with n hV hConc x hx y hy hxy
  have hxδ : x+δ∈Icc l (u+w) :=
    ⟨hx.1.trans (le_add_of_nonneg_right hd.le),add_le_add hx.2 hdw⟩
  have hRef := hSlope x (hSub hx) (x+δ) hxδ (le_add_of_nonneg_right hd.le)
  rw [add_sub_cancel_left] at hRef
  have hv₁ := (abs_le.mp (hV x (hSub hx))).2
  have hv₂ := (abs_le.mp (hV (x+δ) hxδ)).1
  have hv₃ := (abs_le.mp (hV y (hSub hy))).1
  have hvBig := hSlope x (hSub hx) y (hSub hy) hxy.le
  dsimp only [ε] at hv₁ hv₂ hv₃
  by_cases h : y-x≤δ
  · let t := (y-x)/δ
    have ht : 0<t := div_pos (sub_pos.mpr hxy) hd
    have ht₁ : t≤1 := (div_le_one₀ hd).2 h
    have htx : t*δ=y-x := div_mul_cancel₀ _ hd.ne'
    have heq : (1-t)*x+t*(x+δ)=y := by
      calc
        _ = x+t*δ := by ring
        _ = y := by rw [htx]; ring
    have hJ := hConc.2 (hSub hx) hxδ (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul,heq] at hJ
    have hC := mul_le_mul_of_nonneg_right hdk hd.le
    have hMain : k*δ/2≤H n (x+δ)-H n x-M*δ^2 := by
      nlinarith only [hRef,hv₁,hv₂,hC]
    have hSquare : (1-t)*x^2+t*(x+δ)^2-y^2=t*(1-t)*δ^2 := by
      rw [←heq]
      ring
    have hRewrite :
        H n y-H n x-t*(H n (x+δ)-H n x-M*δ^2) =
        (H n y-M*y^2-((1-t)*(H n x-M*x^2)+t*(H n (x+δ)-M*(x+δ)^2)))+
          M*t^2*δ^2 := by
      linear_combination -M*hSquare
    have hPos : 0<t*(k*δ/2) := mul_pos ht (by positivity)
    have hErr : 0≤M*t^2*δ^2 := by positivity
    have hT := mul_le_mul_of_nonneg_left hMain ht.le
    have hDel : 0≤H n y-H n x-t*(H n (x+δ)-H n x-M*δ^2) := by
      rw [hRewrite]
      exact add_nonneg (sub_nonneg.mpr hJ) hErr
    linarith only [hPos,hT,hDel]
  · have hP := mul_lt_mul_of_pos_left (lt_of_not_ge h) hk
    linarith only [hP,hvBig,hv₁,hv₃,hKδ]

#print axioms eventually_strictMonoOn_of_oneSidedCurvature

end
end FeigenbaumTangency
