import Mathlib

namespace BasinCrisis

open Set Function Filter
open scoped Topology NNReal

section

variable {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]

/-- The moving-barrier slope equation (on the normalized critical circle).
The multiplier can depend on phase. There is no restriction on angular
shear off the circle in this linear equation. -/
theorem moving_barrier_slope (T : Θ ≃ₜ Θ) (multiplier d : C(Θ,ℝ)) {Λ : ℝ}
    (hΛ : 1<Λ) (hmultiplier : ∀ θ, Λ ≤ multiplier θ) :
    ∃! l : C(Θ,ℝ), ∀ θ, multiplier θ*l (T θ)=l θ+d θ := by
  have hΛ₀ : 0<Λ := zero_lt_one.trans hΛ
  have hpos θ : 0 < multiplier θ := hΛ₀.trans_le (hmultiplier θ)
  let A := fun l : C(Θ,ℝ) =>
    (⟨fun y => (l (T.symm y)+d (T.symm y))/multiplier (T.symm y),by
      exact ((l.continuous.comp T.symm.continuous).add (d.continuous.comp T.symm.continuous)).div
        (multiplier.continuous.comp T.symm.continuous) (fun y => (hpos (T.symm y)).ne')⟩ : C(Θ,ℝ))
  let q : ℝ≥0 := ⟨Λ⁻¹,inv_nonneg.mpr hΛ₀.le⟩
  have hq : q<1 := by
    change Λ⁻¹<1
    exact inv_lt_one_of_one_lt₀ hΛ
  have hLip : LipschitzWith q A := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg q.coe_nonneg (norm_nonneg _))).mpr
    intro x
    change ‖(f (T.symm x)+d (T.symm x))/multiplier (T.symm x)-
        (g (T.symm x)+d (T.symm x))/multiplier (T.symm x)‖ ≤ Λ⁻¹*‖f-g‖
    rw [← sub_div,add_sub_add_right_eq_sub,Real.norm_eq_abs,abs_div,abs_of_pos (hpos _),
      div_eq_mul_inv]
    have hnorm : |f (T.symm x)-g (T.symm x)|≤ ‖f-g‖ := by
      simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using
        (f-g).norm_coe_le_norm (T.symm x)
    exact (mul_le_mul hnorm (inv_anti₀ hΛ₀ (hmultiplier _)) (inv_nonneg.mpr (hpos _).le)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hA : ContractingWith q A := ⟨hq,hLip⟩
  let l := hA.fixedPoint A
  have hl : A l=l := hA.fixedPoint_isFixedPt
  have hl' (θ : Θ) : multiplier θ*l (T θ)=l θ+d θ := by
    have h := congrArg (fun f : C(Θ,ℝ) => f (T θ)) hl
    change (l (T.symm (T θ))+d (T.symm (T θ)))/multiplier (T.symm (T θ))=l (T θ) at h
    rw [T.symm_apply_apply] at h
    exact (mul_comm _ _).trans ((div_eq_iff (hpos θ).ne').mp h).symm
  refine ⟨l,hl',?_⟩
  intro l' hl'
  apply hA.fixedPoint_unique
  ext y
  change (l' (T.symm y)+d (T.symm y))/multiplier (T.symm y)=l' y
  apply (div_eq_iff (hpos _).ne').mpr
  have h := hl' (T.symm y)
  rw [T.apply_symm_apply,mul_comm] at h
  exact h.symm

end

/-- A phase-dependent slope needs only continuity in the tangential
coordinate for this first-order calculation: the normal term vanishes
on the critical circle. -/
theorem vanishing_factor_derivative {X L : ℝ→ℝ} {multiplier : ℝ}
    (hX : HasDerivAt X multiplier 0) (hX₀ : X 0=0) (hL : ContinuousAt L 0) :
    HasDerivAt (fun t => X t*L t) (multiplier*L 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hx := hX.tendsto_slope_zero
  simp only [zero_add,hX₀,sub_zero,smul_eq_mul] at hx
  have hl : Tendsto L (𝓝[≠] 0) (𝓝 (L 0)) := hL.tendsto.mono_left nhdsWithin_le_nhds
  apply (hx.mul hl).congr
  intro t
  simp only [zero_add,hX₀,zero_mul,sub_zero,smul_eq_mul]
  ring

/-- First-order cancellation in the actual residual expression,
using the slope equation and the normalized vertical derivative. -/
theorem barrier_residual_jet {Θ : Type*} [TopologicalSpace Θ]
    {X Y : ℝ→ℝ} {shift : ℝ→Θ} {l : Θ→ℝ} {θ θ' : Θ} {multiplier d : ℝ}
    (hX : HasDerivAt X multiplier 0) (hX₀ : X 0=0)
    (hY : HasDerivAt Y (d+l θ) 0) (hY₀ : Y 0=0)
    (hs : ContinuousAt shift 0) (hs₀ : shift 0=θ') (hl : Continuous l)
    (hEq : multiplier*l θ'=l θ+d) :
    (Y 0-X 0*l (shift 0)=0) ∧ HasDerivAt (fun t => Y t-X t*l (shift t)) 0 0 := by
  refine ⟨by simp [hX₀,hY₀],?_⟩
  have hmul := vanishing_factor_derivative hX hX₀ (hl.continuousAt.comp hs)
  have hder := hY.sub hmul
  have he : d+l θ-multiplier*l (shift 0)=0 := by rw [hs₀,hEq]; ring
  change HasDerivAt (fun t => Y t-X t*l (shift t)) (d+l θ-multiplier*l (shift 0)) 0 at hder
  rwa [he] at hder

#print axioms moving_barrier_slope
#print axioms barrier_residual_jet

end BasinCrisis
