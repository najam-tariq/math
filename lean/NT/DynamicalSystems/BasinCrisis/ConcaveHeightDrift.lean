import NT.DynamicalSystems.BasinCrisis.BarrierSign
import NT.DynamicalSystems.BasinCrisis.ReferenceEscape
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BasinCrisis

open Set Function
noncomputable section

/-- A uniformly negative parameter derivative, with both sides of
its magnitude controlled, gives a comparable drift at every fixed
height and phase. -/
theorem height_parameter_drop {f : ℝ→ℝ} {μ₀ μ₁ m M : ℝ} (hμ : μ₀≤μ₁)
    (hf : ∀ u ∈ Icc μ₀ μ₁, DifferentiableAt ℝ f u)
    (hD : ∀ u ∈ Icc μ₀ μ₁, -M≤deriv f u ∧ deriv f u≤-m) :
    -M*(μ₁-μ₀)≤f μ₁-f μ₀ ∧ f μ₁-f μ₀≤-m*(μ₁-μ₀) := by
  let g (a u : ℝ) := f u+a*u
  have hd (a u : ℝ) (hu : u∈Icc μ₀ μ₁) : HasDerivAt (g a) (deriv f u+a) u := by
    simpa only [mul_one] using ((hf u hu).hasDerivAt.add ((hasDerivAt_id u).const_mul a))
  have hm : MonotoneOn (g M) (Icc μ₀ μ₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd M u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd M u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd M u (interior_subset hu)).deriv]; linarith only [(hD u (interior_subset hu)).1])
  have hM : AntitoneOn (g m) (Icc μ₀ μ₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hd m u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd m u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd m u (interior_subset hu)).deriv]; linarith only [(hD u (interior_subset hu)).2])
  have h₀ : μ₀∈Icc μ₀ μ₁ := ⟨le_rfl,hμ⟩
  have h₁ : μ₁∈Icc μ₀ μ₁ := ⟨hμ,le_rfl⟩
  have he₁ := hm h₀ h₁ hμ
  have he₂ := hM h₀ h₁ hμ
  dsimp only [g] at he₁ he₂
  exact ⟨by linarith only [he₁],by linarith only [he₂]⟩

/-- The tangent height update at contact has a negative quadratic
drift on both sides whenever its curvature is uniformly negative. -/
theorem critical_concave_height_drift {f : ℝ→ℝ} {r c C : ℝ}
    (hr : 0≤r) (hf : ContDiff ℝ 2 f) (hzero : f 0=0) (htan : deriv f 0=1)
    (hCurv : ∀ w, |w|≤r → -C≤deriv (deriv f) w ∧ deriv (deriv f) w≤-c) :
    ∀ w, |w|≤r → -(C/2)*w^2≤f w-w ∧ f w-w≤-(c/2)*w^2 := by
  let R := fun w => f w-w
  let D := fun w => deriv f w-1
  let E := deriv (deriv f)
  have hff := hf.differentiable (by norm_num)
  have hf₂ := hf.differentiable_deriv_two
  have hr0 : R 0=0 := by simp [R,hzero]
  have hd0 : D 0=0 := by simp [D,htan]
  have hR (w : ℝ) : HasDerivAt R (D w) w := (hff w).hasDerivAt.sub (hasDerivAt_id w)
  have hD (w : ℝ) : HasDerivAt D (E w) w := (hf₂ w).hasDerivAt.sub_const 1
  intro w hw
  have hLo := barrier_residual_quadratic (R:=R) (D:=D) (E:=E) (κ:=-C) hr hr0 hd0
    (fun z _ => hR z) (fun z _ => hD z) (fun z hz => (hCurv z (abs_le.mpr hz)).1)
    w (abs_le.mp hw)
  have hHi := barrier_residual_quadratic (R:=fun w => -R w) (D:=fun w => -D w)
    (E:=fun w => -E w) (κ:=c) hr
    (by change -R 0=0; rw [hr0,neg_zero]) (by change -D 0=0; rw [hd0,neg_zero])
    (fun z _ => (hR z).neg) (fun z _ => (hD z).neg)
    (fun z hz => by have h := (hCurv z (abs_le.mpr hz)).2; linarith only [h])
    w (abs_le.mp hw)
  dsimp only [R] at hLo hHi
  exact ⟨by linarith only [hLo],by linarith only [hHi]⟩

/-- Move the critical quadratic drift to either side of the
bifurcation, using the actual parameter derivative along the box. -/
theorem concave_height_drift_before
    {G : ℝ→ℝ→ℝ→ℝ} {μc μ r c C m M : ℝ} (hμ : μ≤μc) (hr : 0≤r)
    (hf : ∀ θ, ContDiff ℝ 2 (G μc θ)) (hzero : ∀ θ, G μc θ 0=0)
    (htan : ∀ θ, deriv (G μc θ) 0=1)
    (hCurv : ∀ θ w, |w|≤r → -C≤deriv (deriv (G μc θ)) w ∧ deriv (deriv (G μc θ)) w≤-c)
    (hPar : ∀ θ w u, |w|≤r → u∈Icc μ μc →
      DifferentiableAt ℝ (fun z => G z θ w) u ∧
        (-M≤deriv (fun z => G z θ w) u ∧ deriv (fun z => G z θ w) u≤-m)) :
    ∀ θ w, |w|≤r →
      m*(μc-μ)-(C/2)*w^2≤G μ θ w-w ∧ G μ θ w-w≤M*(μc-μ)-(c/2)*w^2 := by
  intro θ w hw
  have hC := critical_concave_height_drift hr (hf θ) (hzero θ) (htan θ) (hCurv θ) w hw
  have hP := height_parameter_drop hμ (fun u hu => (hPar θ w u hw hu).1)
    (fun u hu => (hPar θ w u hw hu).2)
  exact ⟨by linarith only [hC.1,hP.2],by linarith only [hC.2,hP.1]⟩

theorem concave_height_drift_after
    {G : ℝ→ℝ→ℝ→ℝ} {μc μ r c C m M : ℝ} (hμ : μc≤μ) (hr : 0≤r)
    (hf : ∀ θ, ContDiff ℝ 2 (G μc θ)) (hzero : ∀ θ, G μc θ 0=0)
    (htan : ∀ θ, deriv (G μc θ) 0=1)
    (hCurv : ∀ θ w, |w|≤r → -C≤deriv (deriv (G μc θ)) w ∧ deriv (deriv (G μc θ)) w≤-c)
    (hPar : ∀ θ w u, |w|≤r → u∈Icc μc μ →
      DifferentiableAt ℝ (fun z => G z θ w) u ∧
        (-M≤deriv (fun z => G z θ w) u ∧ deriv (fun z => G z θ w) u≤-m)) :
    ∀ θ w, |w|≤r →
      -M*(μ-μc)-(C/2)*w^2≤G μ θ w-w ∧ G μ θ w-w≤-m*(μ-μc)-(c/2)*w^2 := by
  intro θ w hw
  have hC := critical_concave_height_drift hr (hf θ) (hzero θ) (htan θ) (hCurv θ) w hw
  have hP := height_parameter_drop hμ (fun u hu => (hPar θ w u hw hu).1)
    (fun u hu => (hPar θ w u hw hu).2)
  exact ⟨by linarith only [hC.1,hP.1],by linarith only [hC.2,hP.2]⟩

#print axioms height_parameter_drop
#print axioms critical_concave_height_drift
#print axioms concave_height_drift_before
#print axioms concave_height_drift_after

end
end BasinCrisis
