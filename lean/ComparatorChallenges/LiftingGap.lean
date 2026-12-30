/- Frozen reference for family 014. Keep separate from the candidate import graph. -/
import NT.DiscreteGeometry.LiftingGap.SplineSamples
import NT.DiscreteGeometry.LiftingGap.CommutingObstruction

namespace CohnElkies
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem corrected_upper_slope (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ 1) :
    |(∫ t, (c*squaredSinc t+splineTransform t)*kernel ε t)-(c+5/12)*ε| ≤ 3*ε^2 := by
  have hS := integrable_mul_kernel squaredSinc_integrable ε
  have hL : Integrable (fun t => leading t*kernel ε t) := by
    apply integrable_mul_kernel
    unfold leading
    refine squaredSinc_integrable.mul_bdd (c := 2) (by unfold sinSq; fun_prop) ?_
    exact Eventually.of_forall fun t => by
      have h := sinSq_bdd t
      have h' := pow_le_pow_left₀ h.1 h.2 2
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [sq_nonneg (sinSq t)]
  have hE := spline_remainder_integrable ε
  have hK : Integrable (fun t => splineTransform t*kernel ε t) := by
    convert hE.add hL using 1
    funext t; simp only [Pi.add_apply]; ring
  have hI : (∫ t, squaredSinc t*kernel ε t)=ε := by
    have he := kernel_eval ε 0
    simp only [cosine,mul_zero,zero_mul,Real.cos_zero,mul_one,zero_add,zero_sub,tent_even ε] at he
    rw [he]
    unfold tent
    simp only [abs_zero,sub_zero,abs_of_nonneg hε,max_eq_left (by norm_num : (0:ℝ)≤1),
      max_eq_left (sub_nonneg.2 h1)]
    ring
  have he (t : ℝ) : (c*squaredSinc t+splineTransform t)*kernel ε t =
      c*(squaredSinc t*kernel ε t)+splineTransform t*kernel ε t := by ring
  simp_rw [he]
  rw [integral_add (hS.const_mul c) hK,integral_const_mul,hI]
  have hQ : c*ε+(∫ t,splineTransform t*kernel ε t)-(c+5/12)*ε =
      (∫ t,splineTransform t*kernel ε t)-(5/12)*ε := by ring
  rw [hQ]
  exact spline_tail_correction hε h1

/-- The exact verified failure of the archived argument and the supported
necessary condition. This theorem does not assert a resolution of the
universal lifting conjecture. -/
theorem documented_lifting_obstruction :
    (∀ c ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      |(∫ t, (c*squaredSinc t+splineTransform t)*kernel ε t)-(c+5/12)*ε| ≤ 3*ε^2) ∧
    (¬ Integrable (fun t => t^2*|splineTransform t|)) ∧
    (∀ (f g : ℝ → ℝ) (b : ℝ) (a : ℤ → ℝ),
      OptimalInput f b → g=(fun t => realTransform f t-f t) →
      (∀ n : ℤ, n≠0 → rightSlopeAt g n (a n)) →
      Summable (fun n : ℤ => |(n:ℝ)*a n|) ∧ (∑' n : ℤ, (n:ℝ)*a n)=f 0) ∧
    (∀ (f : ℝ → ℝ) (b c : ℝ),
      OptimalInput f b → draftFunction c=(fun t => realTransform f t-f t) → f 0=c+1/2) ∧
    (∀ (p : ℝ → ℝ) (k : ℕ), Integrable p → Continuous p → Function.Even p →
      Tendsto p atTop (𝓝 0) → realTransform p 0= -p 0 → 0<k →
      (∀ x : ℝ, 1 ≤ x → 0 ≤ (periodicMultiplier x)^k*cd k p x) → p=0) :=
  ⟨fun c _ => corrected_upper_slope c, spline_infinite_second_moment,
    fun _ _ _ a h hL hA => h.necessary_weighted_slopes hL (a := a) hA,
    fun _ _ _ h => draft_lift_zero_value h,
    fun _ _ hp hc he hd hf hk => commuting_operator_failure hp hc he hd hf hk⟩

#print axioms documented_lifting_obstruction
end
end CohnElkies
