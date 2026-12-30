import NT.DynamicalSystems.BasinCrisis.MovingBarrierAxisCoefficients

namespace BasinCrisis

open Set Function
open scoped Topology
noncomputable section

/-- A single uniform bound on the log multiplier and a small forcing
through order two give a slope small through order two. Rescaling
only the forcing preserves the multiplier's full variation. -/
theorem moving_barrier_slope_c2_small
    (α L M e : ℝ) (hL : 0 < L) (hM : 1 ≤ M) (he : 0 ≤ e)
    {g g₁ g₂ d d₁ d₂ : ℝ→ℝ}
    (hg : Periodic g 1) (hd : Periodic d 1)
    (hgL : ∀ x, L ≤ g x)
    (hgD : ∀ x, HasDerivAt g (g₁ x) x) (hgDD : ∀ x, HasDerivAt g₁ (g₂ x) x) (hgC : Continuous g₂)
    (hdD : ∀ x, HasDerivAt d (d₁ x) x) (hdDD : ∀ x, HasDerivAt d₁ (d₂ x) x) (hdC : Continuous d₂)
    (hg₁ : ∀ x, ‖g₁ x‖ ≤ M) (hg₂ : ∀ x, ‖g₂ x‖ ≤ M)
    (hd₀ : ∀ x, ‖d x‖ ≤ e) (hd₁ : ∀ x, ‖d₁ x‖ ≤ e) (hd₂ : ∀ x, ‖d₂ x‖ ≤ e) :
    let B : MovingBarrierSeriesMajorants (Real.exp (-L)) M := {}
    ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ x, Real.exp (g x)*l (x+α)=l x+d x) ∧
      (∀ x, ‖l x‖ ≤ e*∑' n, B.term n) ∧
      (∀ x, ‖deriv l x‖ ≤ e*∑' n, B.first n) ∧
      (∀ x, ‖deriv (deriv l) x‖ ≤ e*∑' n, B.second n) := by
  dsimp only
  rcases he.eq_or_lt with rfl | he'
  · have hzero (x : ℝ) : d x=0 := norm_eq_zero.mp (le_antisymm (hd₀ x) (norm_nonneg _))
    exact ⟨fun _ => 0,fun _ => rfl,contDiff_const,fun x => by simp [hzero x],
      fun _ => by simp,fun _ => by simp,fun _ => by simp⟩
  let rescale (f : ℝ→ℝ) (x : ℝ) := e⁻¹*f x
  have hRescale {f : ℝ→ℝ} (h : ∀ x, ‖f x‖ ≤ e) (x : ℝ) : ‖rescale f x‖ ≤ M := by
    change ‖e⁻¹ * f x‖ ≤ M
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr he'.le)]
    exact ((mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr he'.le)).trans_eq
      (inv_mul_cancel₀ he'.ne')).trans hM
  have hdp : Periodic (rescale d) 1 := fun x => by simp only [rescale,hd x]
  have hdd (x : ℝ) : HasDerivAt (rescale d) (rescale d₁ x) x := (hdD x).const_mul _
  have hddd (x : ℝ) : HasDerivAt (rescale d₁) (rescale d₂ x) x := (hdDD x).const_mul _
  obtain ⟨u,hup,hu,huEq,hu₀,hu₁,hu₂,_,_⟩ := moving_barrier_slope_c2 α L M hL hg hdp hgL
    hgD hgDD hgC hdd hddd (continuous_const.mul hdC) hg₁ hg₂
    (hRescale hd₀) (hRescale hd₁) (hRescale hd₂)
  let l (x : ℝ) := e*u x
  have hDu (x : ℝ) : HasDerivAt u (deriv u x) x := (hu.differentiable (by norm_num) x).hasDerivAt
  have hDu₂ (x : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    ((ContDiff.deriv' (n := 1) hu).differentiable_one x).hasDerivAt
  have hDl : deriv l=fun x => e*deriv u x := funext fun x => ((hDu x).const_mul e).deriv
  have hD₂l : deriv (deriv l)=fun x => e*deriv (deriv u) x := by
    rw [hDl]
    exact funext fun x => ((hDu₂ x).const_mul e).deriv
  refine ⟨l,fun x => by simp only [l,hup x],contDiff_const.mul hu,?_,?_,?_,?_⟩
  · intro x
    have h := congrArg (e * ·) (huEq x)
    change e*(Real.exp (g x)*u (x+α))=e*(u x+e⁻¹*d x) at h
    rw [mul_add,←mul_assoc e e⁻¹,mul_inv_cancel₀ he'.ne',one_mul] at h
    simpa only [l,mul_left_comm (Real.exp (g x))] using h
  · intro x
    change ‖e*u x‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg he'.le]
    exact mul_le_mul_of_nonneg_left (hu₀ x) he'.le
  · intro x
    rw [hDl,norm_mul,Real.norm_of_nonneg he'.le]
    exact mul_le_mul_of_nonneg_left (hu₁ x) he'.le
  · intro x
    rw [hD₂l,norm_mul,Real.norm_of_nonneg he'.le]
    exact mul_le_mul_of_nonneg_left (hu₂ x) he'.le

#print axioms moving_barrier_slope_c2_small

end
end BasinCrisis
