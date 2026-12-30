import NT.DynamicalSystems.BasinCrisis.LiftedOrbitSplitting

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def liftTaylorRemainder (L : LiftState→LiftState) (p u : LiftState) : LiftState :=
  L (p+u)-L p-fderiv ℝ L p u

@[simp] theorem liftTaylorRemainder_zero (L : LiftState→LiftState) (p : LiftState) :
    liftTaylorRemainder L p 0=0 := by simp [liftTaylorRemainder]

def LiftTaylorBoundOn (L : LiftState→LiftState) (lo hi H : ℝ) : Prop :=
  ∀ p : LiftState, p.2.2∈Icc lo hi → ∀ r : ℝ, r≤1 →
    ∀ u v : LiftState, ‖u‖≤r → ‖v‖≤r →
      ‖liftTaylorRemainder L p u-liftTaylorRemainder L p v‖≤H*r*‖u-v‖

/-- A two-point Taylor remainder bound around any lift in the
closed band, including its endpoints. The Hessian is controlled
on a wider band using the deck identity. -/
theorem uniform_lift_taylor_pair
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L) (hDeck : LiftDeckEquivariant L) (lo hi : ℝ) :
    ∃ H : ℝ, 0≤H ∧ LiftTaylorBoundOn L lo hi H := by
  obtain ⟨_,H,_,hH,hHess⟩ := derivative_bounds_on_lift_band L hL hDeck (lo-1) (hi+1)
  have hD : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hD' : Differentiable ℝ (fderiv ℝ L) :=
    (hL.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable_one
  refine ⟨H,hH,fun p hp r hr u v hu hv => ?_⟩
  let K := Metric.closedBall (0:LiftState) r
  have hK : Convex ℝ K := convex_closedBall _ _
  have hMem (q : LiftState) (hq : q∈Metric.closedBall p r) : q.2.2∈Icc (lo-1) (hi+1) := by
    have hN : ‖q-p‖≤r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hq
    have hz := (norm_snd_le (q-p).2).trans ((norm_snd_le (q-p)).trans hN)
    change ‖q.2.2-p.2.2‖≤r at hz
    rw [Real.norm_eq_abs,abs_le] at hz
    constructor <;> linarith only [hz.1,hz.2,hr,hp.1,hp.2]
  have hDer (z : LiftState) :
      HasFDerivAt (liftTaylorRemainder L p) (fderiv ℝ L (p+z)-fderiv ℝ L p) z := by
    have hAdd : HasFDerivAt (fun y : LiftState => p+y) (ContinuousLinearMap.id ℝ LiftState) z :=
      (hasFDerivAt_id z).const_add p
    simpa only [ContinuousLinearMap.comp_id,liftTaylorRemainder,Function.comp_def] using
      ((((hD (p+z)).hasFDerivAt.comp z hAdd).sub_const (L p)).sub
        ((fderiv ℝ L p).hasFDerivAt (x:=z)))
  have hOp (z : LiftState) (hz : z∈K) : ‖fderiv ℝ L (p+z)-fderiv ℝ L p‖≤H*r := by
    have hz' : ‖z‖≤r := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hz
    have hp' : p∈Metric.closedBall p r := Metric.mem_closedBall_self ((norm_nonneg _).trans hz')
    have hpz : p+z∈Metric.closedBall p r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hz'
    have hJ := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hD' q)
      (fun q hq => (hHess q (hMem q hq)).2) (convex_closedBall p r) hp' hpz
    rw [add_sub_cancel_left] at hJ
    exact hJ.trans (mul_le_mul_of_nonneg_left hz' hH)
  exact hK.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hDer z).hasFDerivWithinAt) hOp
    (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv)
    (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hu)

#print axioms uniform_lift_taylor_pair

end
end BasinCrisis
