import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveContraction

namespace AutonomousStrange.BaseProjective

open Filter Set
open scoped Topology
noncomputable section

theorem planeStep_add (p : Parameter) (θ : UnitAddCircle) (u s : ℂ) :
    planeStep p θ (u+s) = planeStep p θ u+planeStep p θ s := by
  have h : planeStretch p.2.1 (u+s) = planeStretch p.2.1 u+planeStretch p.2.1 s := by
    apply Complex.ext
    · change p.2.1.1⁻¹*(u.re+s.re) = p.2.1.1⁻¹*u.re+p.2.1.1⁻¹*s.re
      exact mul_add _ _ _
    · change p.2.1.1*(u.im+s.im) = p.2.1.1*u.im+p.2.1.1*s.im
      exact mul_add _ _ _
  simp only [planeStep,h,mul_add]

theorem planeOrbit_add (p : Parameter) (θ : UnitAddCircle) (u s : ℂ) (n : ℕ) :
    planeOrbit p θ (u+s) n = planeOrbit p θ u n+planeOrbit p θ s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planeOrbit,planeOrbit,planeOrbit,ih,planeStep_add]

theorem wedge_add_right_self (u s : ℂ) : wedge u (u+s) = wedge u s := by
  simp only [wedge,Complex.add_re,Complex.add_im]
  ring

theorem orbit_norm_eventually_small (p : Parameter) (θ : UnitAddCircle) {s : ℂ} (hs : s≠0)
    {L : ℝ} (hL : L<0) (hG : growthLimit p θ s L) :
    ∀ᶠ n : ℕ in atTop, ‖planeOrbit p θ s n‖ ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hG.eventually (gt_mem_nhds hL)] with n hn h
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hl : Real.log ‖planeOrbit p θ s n‖ < 0 := by
    have hh := (div_lt_iff₀ hp).mp h
    rwa [zero_mul] at hh
  have he := Real.exp_lt_exp.mpr hl
  rw [Real.exp_log (norm_pos_iff.mpr (planeOrbit_ne p θ hs n)),Real.exp_zero] at he
  exact he.le

theorem orbit_norm_sum_eventually_lower (p : Parameter) (θ : UnitAddCircle)
    (u s : ℂ) (hu : u≠0) (hs : s≠0) {κ Lu Ls : ℝ}
    (hκ : 0 < κ) (hPlus : 2*κ<Lu) (hMinus : Ls<0)
    (huG : growthLimit p θ u Lu) (hsG : growthLimit p θ s Ls) :
    ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ)) ≤ ‖planeOrbit p θ (u+s) n‖ := by
  have hExp : Tendsto (fun n : ℕ => Real.exp (κ*(n:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ tendsto_natCast_atTop_atTop)
  filter_upwards [orbit_norm_eventually_lower p θ hu hPlus huG,
    orbit_norm_eventually_small p θ hs hMinus hsG,hExp.eventually_ge_atTop 2] with n huv hsv h₂
  let e := Real.exp (κ*(n:ℝ))
  have hTwo : Real.exp ((2*κ)*(n:ℝ)) = e^2 := by
    rw [show (2*κ)*(n:ℝ)=κ*(n:ℝ)+κ*(n:ℝ) by ring,Real.exp_add,sq]
  have hQuad : e+1 ≤ e^2 := by
    have h₂' : 2≤e := h₂
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂') (by positivity : 0≤e+1)]
  have hTriangle : ‖planeOrbit p θ u n‖ ≤ ‖planeOrbit p θ (u+s) n‖ + ‖planeOrbit p θ s n‖ := by
    rw [planeOrbit_add]
    simpa only [add_sub_cancel_right] using
      norm_sub_le (planeOrbit p θ u n+planeOrbit p θ s n) (planeOrbit p θ s n)
  rw [hTwo] at huv
  exact (show e ≤ ‖planeOrbit p θ (u+s) n‖ by linarith only [hQuad,hTriangle,huv,hsv])

/-- An independent expanding and contracting pair for the exact cocycle is
sufficient to build a response pair. The two lines chosen are u and u+s. -/
theorem response_pair_of_split_growth (p : Parameter) (hα : Irrational p.1)
    (θ : UnitAddCircle) (u s : ℂ) (hus : wedge u s≠0)
    {Lu Ls : ℝ} (hPlus : 0<Lu) (hMinus : Ls<0)
    (huG : growthLimit p θ u Lu) (hsG : growthLimit p θ s Ls) :
    Nonempty (SmoothResponsePair (baseReturn p) Prod.fst Prod.snd) := by
  have hu : u≠0 := by
    rintro rfl
    exact hus (by simp [wedge])
  have hs : s≠0 := by
    rintro rfl
    exact hus (by simp [wedge])
  have huw : wedge u (u+s)≠0 := by rwa [wedge_add_right_self]
  have hw : u+s≠0 := by
    intro he
    exact huw (by simp [he,wedge])
  let κ := Lu/3
  have hκ : 0<κ := by unfold κ; positivity
  have hκ₂ : 2*κ<Lu := by unfold κ; linarith only [hPlus]
  have hκ₁ : κ<Lu := by unfold κ; linarith only [hPlus]
  exact response_pair_of_eventual_growth p hα θ u (u+s) hu hw huw hκ
    (orbit_norm_eventually_lower p θ hu hκ₁ huG)
    (orbit_norm_sum_eventually_lower p θ u s hu hs hκ hκ₂ hMinus huG hsG)

#print axioms planeOrbit_add
#print axioms orbit_norm_sum_eventually_lower
#print axioms response_pair_of_split_growth

end
end AutonomousStrange.BaseProjective
