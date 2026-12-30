import NT.Geometry.VisualDensity.Ideal

open Real Set Filter MeasureTheory
open scoped Topology Matrix

namespace GromovVisual
noncomputable section

def a (b : ℝ) : ℝ := tail b b

def catenoid (b : ℝ) : Set Vec :=
  {x | ∃ r ≥ b, ∃ θ, x = X r (height b r) θ ∨ x = X r (-(2*a b) - height b r) θ}

def mirrorCat (b L : ℝ) : Set Vec := J (E L) '' catenoid b

def W (b L : ℝ) : Set Vec := (catenoid b ∪ mirrorCat b L) ∪ plane (N 0)

def V (b L : ℝ) : Set Vec :=
  (idealCircle (N 0) ∪ idealCircle (N (-(2*a b)))) ∪ idealCircle (J (E L) (N (-(2*a b))))

def foot3 (x : Vec) : Fin 3 → ℝ := ![x 1 / x 0,x 2 / x 0,x 3 / x 0]

def compact (S : Set Vec) : Set (Fin 3 → ℝ) := closure (foot3 '' S)

def hball (w : Vec) (R : ℝ) : Set Vec := {x ∈ H3 | -dot w x < cosh R}

def normalizer (R : ℝ) : ℝ := 2 * π * (cosh R-1)

def densRatio (μ : Measure Vec) (S : Set Vec) (w : Vec) (R : ℝ) : ℝ :=
  (μ (S ∩ hball w R)).toReal / normalizer R

def LocalDensity (μ : Measure Vec) (S : Set Vec) (w : Vec) (d : ℝ) : Prop :=
  Tendsto (densRatio μ S w) (𝓝[>] 0) (𝓝 d)

def viewDir (w x : Vec) : Vec := (-dot w x)⁻¹ • x - w

def view (w : Vec) (I : Set Vec) : Set Vec := viewDir w '' I

def Visual (length : Measure Vec) (w : Vec) (I : Set Vec) : ℝ :=
  (length (view w I)).toReal / (2*π)

theorem catenoid_sub_H3 (b : ℝ) : catenoid b ⊆ H3 := by
  rintro _ ⟨r,_,θ,rfl | rfl⟩ <;> exact X_in_H3 _ _ _

theorem W_sub_H3 {b L : ℝ} (hL : 0 ≤ L) : W b L ⊆ H3 := by
  rintro x ((hx | ⟨w,hw,rfl⟩) | hx)
  · exact catenoid_sub_H3 b hx
  · exact J_on_H3 hL (catenoid_sub_H3 b hw)
  · exact hx.1

theorem measurable_hball (w : Vec) (R : ℝ) : MeasurableSet (hball w R) := by
  have hc : Continuous (fun x : Vec => dot w x) := by
    unfold dot; fun_prop
  have hd : Continuous (fun x : Vec => dot x x) := by
    unfold dot; fun_prop
  exact ((isOpen_lt continuous_const (continuous_apply 0)).measurableSet.inter
    (isClosed_eq hd continuous_const).measurableSet).inter
    (isOpen_lt hc.neg continuous_const).measurableSet

theorem plane_excluded_small_ball {w : Vec} (h : w ∉ plane (N 0))
    (hx : w ∈ H3) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, plane (N 0) ∩ hball w R = ∅ := by
  have hx3 : w 3 ≠ 0 := by
    intro h3
    exact h ⟨hx,(zero_plane w).trans h3⟩
  have hA : 1 < sqrt (1 + w 3^2) := by
    calc
      1 = sqrt 1 := sqrt_one.symm
      _ < sqrt (1+w 3^2) := sqrt_lt_sqrt (by norm_num) (by simp [sq_pos_iff,hx3])
  have H : ∀ᶠ R : ℝ in 𝓝[>] 0, cosh R < sqrt (1+w 3^2) :=
    (continuous_cosh.continuousAt (x := 0)).continuousWithinAt.eventually_lt_const
      (by simpa only [cosh_zero] using hA)
  filter_upwards [H] with R hR
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hy,hballY⟩
  have hy3 := (zero_plane y).symm.trans hy.2
  have hy0 : 0 < y 0 := hy.1.1
  have hw0 : 0 < w 0 := hx.1
  have hyq := hy.1.2
  have hwq := hx.2
  have hdist : -dot w y < cosh R := hballY.2
  have Cauchy : w 1*y 1+w 2*y 2 ≤ sqrt (w 1^2+w 2^2)*sqrt (y 1^2+y 2^2) := by
    have hS := sq_sqrt (show 0 ≤ w 1^2+w 2^2 by positivity)
    have hT := sq_sqrt (show 0 ≤ y 1^2+y 2^2 by positivity)
    have hh : (w 1*y 1+w 2*y 2)^2 ≤
        (sqrt (w 1^2+w 2^2)*sqrt (y 1^2+y 2^2))^2 := by
      rw [mul_pow,hS,hT]; nlinarith only [sq_nonneg (w 1*y 2-w 2*y 1)]
    have hp : 0 ≤ sqrt (w 1^2+w 2^2)*sqrt (y 1^2+y 2^2) := by positivity
    exact le_of_pow_le_pow_left₀ two_ne_zero hp hh
  let u := sqrt (w 1^2+w 2^2)
  let v := sqrt (y 1^2+y 2^2)
  have hu : 0 ≤ u := sqrt_nonneg _
  have hv : 0 ≤ v := sqrt_nonneg _
  have he : (w 0)^2-u^2=1+w 3^2 := by
    dsimp [u]
    rw [sq_sqrt (by positivity)]
    simp [dot] at hwq
    nlinarith only [hwq]
  have hf : (y 0)^2-v^2=1 := by
    dsimp [v]
    rw [sq_sqrt (by positivity)]
    simp [dot,hy3] at hyq
    nlinarith only [hyq]
  have hh : 0 ≤ w 0*y 0-u*v := by
    have hu' : u ≤ w 0 := by nlinarith only [he,hw0,hu,sq_nonneg (w 3)]
    have hv' : v ≤ y 0 := by nlinarith only [hf,hy0,hv]
    exact sub_nonneg.mpr (mul_le_mul hu' hv' hv hw0.le)
  have hs : (w 0*y 0-u*v)^2 ≥ 1+w 3^2 := by
    have h0 : (w 0*y 0-u*v)^2 =
        ((w 0)^2-u^2)*((y 0)^2-v^2)+(w 0*v-y 0*u)^2 := by ring
    rw [h0,he,hf,mul_one]
    linarith only [sq_nonneg (w 0*v-y 0*u)]
  have hbound : sqrt (1+w 3^2) ≤ w 0*y 0-u*v := sqrt_le_iff.mpr ⟨hh,hs⟩
  have Cauchy' : w 1*y 1+w 2*y 2 ≤ u*v := Cauchy
  simp [dot,hy3] at hdist
  linarith only [hbound,Cauchy',hR,hdist]

theorem measure_union_of_zero_inter (μ : Measure Vec) {S T : Set Vec}
    (ht : MeasurableSet T) (h : μ (S ∩ T)=0) : μ (S ∪ T) = μ S+μ T := by
  simpa [h] using measure_union_add_inter (μ := μ) S ht

end
end GromovVisual
