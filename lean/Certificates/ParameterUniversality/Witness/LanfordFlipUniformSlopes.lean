import Witness.LanfordFlipUniformValues
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FeigenbaumTangency.LanfordFlipBox

open Set Filter
open scoped Topology

private theorem slope_from_local_second_bound {f : ℝ→ℝ} {x h e C : ℝ}
    (hh : 0<h) (hC : 0≤C)
    (h0 : |f x|≤e) (h1 : |f (x+h)|≤e)
    (hg : ∀ y∈Icc x (x+h), DifferentiableAt ℝ f y)
    (hg' : ∀ y∈Icc x (x+h), DifferentiableAt ℝ (deriv f) y)
    (h2 : ∀ y∈Icc x (x+h), |deriv (deriv f) y|≤C) :
    |deriv f x|≤2*e/h+C*h := by
  have hx : x<x+h := by linarith
  have fC : ContinuousOn f (Icc x (x+h)) := fun z hz =>
    (hg z hz).continuousAt.continuousWithinAt
  have fD : DifferentiableOn ℝ f (Ioo x (x+h)) := fun z hz =>
    (hg z (Ioo_subset_Icc_self hz)).differentiableWithinAt
  obtain ⟨y,hy,hEq⟩ := exists_deriv_eq_slope f hx fC fD
  have hFirst : |deriv f y|≤2*e/h := by
    rw [hEq,show x+h-x=h by ring,abs_div,abs_of_pos hh]
    exact div_le_div_of_nonneg_right ((abs_sub_le (f (x+h)) 0 (f x)).trans
      (by simp; linarith only [h0,h1])) hh.le
  have hsub : Icc x y ⊆ Icc x (x+h) := Icc_subset_Icc_right hy.2.le
  have gC : ContinuousOn (deriv f) (Icc x y) := fun z hz =>
    (hg' z (hsub hz)).continuousAt.continuousWithinAt
  have gD : DifferentiableOn ℝ (deriv f) (Ioo x y) := fun z hz =>
    (hg' z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨z,hz,hZ⟩ := exists_deriv_eq_slope (deriv f) hy.1 gC gD
  have hsep : 0<y-x := sub_pos.mpr hy.1
  have hZ' : |deriv f y-deriv f x|=|deriv (deriv f) z| *(y-x) := by
    rw [hZ,abs_div,abs_of_pos hsep,div_mul_cancel₀ _ hsep.ne']
  have hSecond : |deriv f y-deriv f x|≤C*h := by
    rw [hZ']
    exact mul_le_mul (h2 z (hsub (Ioo_subset_Icc_self hz)))
      (by linarith only [hy.2]) hsep.le hC
  have hsum := abs_sub_le (deriv f x) (deriv f y) (0:ℝ)
  rw [sub_zero,sub_zero,abs_sub_comm (deriv f x) (deriv f y)] at hsum
  linarith only [hsum,hFirst,hSecond]

/-- Uniformly small value errors and a common local bound on the
second derivative of the error imply uniformly small slope errors
on every smaller spatial interval. Only local differentiability is
required, so the lemma applies to the smooth lifts of actual returns. -/
theorem uniform_slopes_of_uniform_values_and_second_bound
    {I : Set ℝ} {a b u v C : ℝ}
    (ha : a<u) (hb : v<b) (hC : 0≤C)
    {F : ℕ→ℝ→ℝ→ℝ} {G : ℝ→ℝ→ℝ}
    (hV : ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈Ioo a b, |F n s x-G s x|≤ε)
    (hD : ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈Ioo a b,
      DifferentiableAt ℝ (F n s) x ∧ DifferentiableAt ℝ (G s) x ∧
      DifferentiableAt ℝ (deriv (fun y => F n s y-G s y)) x ∧
      |deriv (deriv (fun y => F n s y-G s y)) x|≤C) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈Icc u v,
      |deriv (F n s) x-deriv (G s) x|≤ε := by
  intro ε hε
  let step := min ((b-v)/2) (ε/(2*(C+1)))
  have hC1 : 0<C+1 := by positivity
  have hs : 0<step := lt_min (half_pos (sub_pos.mpr hb)) (by positivity)
  have hsb : step≤(b-v)/2 := min_le_left _ _
  have hse : step≤ε/(2*(C+1)) := min_le_right _ _
  have hCE : C*step≤ε/2 := by
    have hA := (le_div_iff₀ (by positivity : (0:ℝ)<2*(C+1))).mp hse
    nlinarith only [hA,hs.le]
  have hη : 0<ε*step/4 := by positivity
  filter_upwards [hV (ε*step/4) hη,hD] with n hVals hDiff
  intro s hsI x hx
  have hSub : Icc x (x+step)⊆Ioo a b := by
    intro y hy
    exact ⟨ha.trans_le (hx.1.trans hy.1),by linarith only [hsb,hx.2,hy.2,hb]⟩
  have hx0 : x∈Icc x (x+step) := left_mem_Icc.mpr (by linarith only [hs])
  have hx1 : x+step∈Icc x (x+step) := right_mem_Icc.mpr (by linarith only [hs])
  let f := fun y => F n s y-G s y
  have hN := slope_from_local_second_bound (f:=f) (x:=x) hs hC (hVals s hsI x (hSub hx0))
    (hVals s hsI (x+step) (hSub hx1))
    (fun y hy => (hDiff s hsI y (hSub hy)).1.sub (hDiff s hsI y (hSub hy)).2.1)
    (fun y hy => (hDiff s hsI y (hSub hy)).2.2.1)
    (fun y hy => (hDiff s hsI y (hSub hy)).2.2.2)
  have hAt := hDiff s hsI x (hSub hx0)
  have hf : deriv f x=deriv (F n s) x-deriv (G s) x := deriv_sub hAt.1 hAt.2.1
  rw [←hf]
  exact hN.trans (by
    rw [show 2*(ε*step/4)/step=ε/2 by field_simp [hs.ne'] <;> ring]
    linarith only [hCE])

#print axioms uniform_slopes_of_uniform_values_and_second_bound
end FeigenbaumTangency.LanfordFlipBox
