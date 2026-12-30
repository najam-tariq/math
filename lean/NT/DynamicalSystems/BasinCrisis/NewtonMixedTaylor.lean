import NT.DynamicalSystems.BasinCrisis.NewtonAmbientTaylor

namespace BasinCrisis

open Metric Set

noncomputable section

def newtonTaylorRemainder {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (F : E → G) (D : E → E →L[ℂ] G) (x w : E) : G :=
  F (x+w)-F x-D x w

private theorem taylor_ball_add_mem {E : Type*} [NormedAddCommGroup E]
    {c x v : E} {r M : ℝ} (hx : x ∈ closedBall c (r-M)) (hv : ‖v‖ ≤ M) :
    x+v ∈ closedBall c r := by
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  rw [show x+v-c=(x-c)+v by abel]
  exact (norm_add_le _ _).trans (by linarith)

set_option maxHeartbeats 750000 in
/-- Compare the remainders of two genuine linearizations in the same
ball. Bounded Hessian controls a change of increment; variation of
the Hessian controls a change of base point, with two increment
factors. No symmetry of the chosen Hessian representation is needed. -/
theorem newton_mixed_taylor_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : E → G} {D : E → E →L[ℂ] G} {H : E → E →L[ℂ] E →L[ℂ] G}
    {c x y w v : E} {r M B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hx : x ∈ closedBall c (r-M)) (hy : y ∈ closedBall c (r-M))
    (hw : ‖w‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hD : ∀ z ∈ closedBall c r, HasFDerivAt F (D z) z)
    (hH : ∀ z ∈ closedBall c r, HasFDerivAt D (H z) z)
    (hHB : ∀ z ∈ closedBall c r, ‖H z‖ ≤ B)
    (hHL : ∀ z ∈ closedBall c r, ∀ z' ∈ closedBall c r,
      ‖H z-H z'‖ ≤ L*‖z-z'‖) :
    ‖newtonTaylorRemainder F D x w-newtonTaylorRemainder F D y v‖ ≤
      B*M*‖w-v‖+L*‖v‖^2*‖x-y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hv
  have hxc : x ∈ closedBall c r := closedBall_subset_closedBall (by linarith) hx
  have hu (u : E) (hu : u ∈ closedBall x M) : u ∈ closedBall c r := by
    have hv' : ‖u-x‖ ≤ M := by simpa only [mem_closedBall,dist_eq_norm] using hu
    simpa only [add_sub_cancel] using taylor_ball_add_mem hx hv'
  have hxv : x+v ∈ closedBall x M := by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hv
  have hxw : x+w ∈ closedBall x M := by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hw
  have hdiff (u : E) (hh : u ∈ closedBall x M) : ‖D u-D x‖ ≤ B*M := by
    have he := (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hH z hz).hasFDerivWithinAt) hHB hxc (hu u hh)
    have hm : ‖u-x‖ ≤ M := by simpa only [mem_closedBall,dist_eq_norm] using hh
    exact he.trans (mul_le_mul_of_nonneg_left hm hB)
  have hStep : ‖newtonTaylorRemainder F D x w-newtonTaylorRemainder F D x v‖ ≤ B*M*‖w-v‖ := by
    let R := fun u : E => F u-D x u
    have hder (u : E) (hh : u ∈ closedBall x M) : HasFDerivWithinAt R (D u-D x) (closedBall x M) u :=
      ((hD u (hu u hh)).sub (D x).hasFDerivAt).hasFDerivWithinAt
    have he := (convex_closedBall x M).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hder hdiff hxv hxw
    rw [show x+w-(x+v)=w-v by abel] at he
    unfold newtonTaylorRemainder
    convert he using 1
    simp only [R,map_add]
    congr 1
    abel
  have hMixed (a : E) (ha : a ∈ closedBall (0:E) ‖v‖) :
      ‖D (x+a)-D (y+a)-(D x-D y)‖ ≤ (L*‖v‖)*‖x-y‖ := by
    have hma : ‖a‖ ≤ ‖v‖ := by simpa only [mem_closedBall,dist_zero_right] using ha
    let R := fun z : E => D (z+a)-D z
    have hder (z : E) (hz : z ∈ closedBall c (r-M)) :
        HasFDerivWithinAt R (H (z+a)-H z) (closedBall c (r-M)) z := by
      have hz' := taylor_ball_add_mem hz (hma.trans hv)
      have hh := (hH (z+a) hz').comp z ((hasFDerivAt_id z).add_const a)
      rw [ContinuousLinearMap.comp_id] at hh
      exact (hh.sub (hH z (closedBall_subset_closedBall (by linarith) hz))).hasFDerivWithinAt
    have hL' (z : E) (hz : z ∈ closedBall c (r-M)) : ‖H (z+a)-H z‖ ≤ L*‖v‖ := by
      have hh := hHL _ (taylor_ball_add_mem hz (hma.trans hv)) _ (closedBall_subset_closedBall (by linarith) hz)
      rw [add_sub_cancel_left] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hma hL)
    have he := (convex_closedBall c (r-M)).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hL' hy hx
    convert he using 1
    dsimp [R]
    abel
  have hBase : ‖newtonTaylorRemainder F D x v-newtonTaylorRemainder F D y v‖ ≤ L*‖v‖^2*‖x-y‖ := by
    let R := fun a : E => F (x+a)-F (y+a)-(D x-D y) a
    have hder (a : E) (ha : a ∈ closedBall (0:E) ‖v‖) :
        HasFDerivWithinAt R (D (x+a)-D (y+a)-(D x-D y)) (closedBall (0:E) ‖v‖) a := by
      have hma : ‖a‖ ≤ ‖v‖ := by simpa only [mem_closedBall,dist_zero_right] using ha
      have hX := (hD (x+a) (taylor_ball_add_mem hx (hma.trans hv))).comp a ((hasFDerivAt_id a).const_add x)
      have hY := (hD (y+a) (taylor_ball_add_mem hy (hma.trans hv))).comp a ((hasFDerivAt_id a).const_add y)
      rw [ContinuousLinearMap.comp_id] at hX hY
      exact ((hX.sub hY).sub (D x-D y).hasFDerivAt).hasFDerivWithinAt
    have he := (convex_closedBall (0:E) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hMixed
      (mem_closedBall_self (norm_nonneg _)) (show v ∈ closedBall (0:E) ‖v‖ by simp [mem_closedBall])
    rw [sub_zero] at he
    calc
      _ = ‖R v-R 0‖ := by unfold newtonTaylorRemainder R; simp only [add_zero,map_zero,sub_zero,
        ContinuousLinearMap.sub_apply]; abel
      _ ≤ _ := he.trans_eq (by ring)
  have he : newtonTaylorRemainder F D x w-newtonTaylorRemainder F D y v =
      (newtonTaylorRemainder F D x w-newtonTaylorRemainder F D x v)+
      (newtonTaylorRemainder F D x v-newtonTaylorRemainder F D y v) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hStep hBase)

#print axioms newton_mixed_taylor_bound

end
end BasinCrisis
