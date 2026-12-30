import NT.DynamicalSystems.SpatialUniversality.TileSlope

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def primitive (D : ℝ→ℝ) (x : ℝ) := 1 + ∫ y in (0:ℝ)..x, D y

variable {a : ℝ} {D : ℝ→ℝ} (hD : TileSlope a D)

theorem TileSlope.hasDeriv (h : TileSlope a D) (x : ℝ) :
    HasDerivAt (primitive D) (D x) x :=
  (intervalIntegral.integral_hasDerivAt_right (h.cont.intervalIntegrable 0 x)
    h.cont.stronglyMeasurable.stronglyMeasurableAtFilter h.cont.continuousAt).const_add _

theorem TileSlope.smooth (h : TileSlope a D) : ContDiff ℝ 1 (primitive D) :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (h.hasDeriv x).differentiableAt,
    by rw [show deriv (primitive D)=D from funext fun x => (h.hasDeriv x).deriv]; exact h.cont⟩

theorem TileSlope.parabola (h : TileSlope a D) (ha : ScaleRange a) {x : ℝ} (hx : x≤a) :
    primitive D x=1-x^2/a := by
  have hp := ha.pos
  have hder (y : ℝ) (hy : y∈uIcc 0 x) :
      HasDerivAt (fun t : ℝ => 1-t^2/a) (D y) y := by
    rw [h.tip y (hy.2.trans (max_le hp.le hx))]
    convert (hasDerivAt_const y (1:ℝ)).sub (((hasDerivAt_id y).pow 2).div_const a) using 1
    simp only [id_eq]
    ring
  rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt hder (h.cont.intervalIntegrable _ _)]
  ring

theorem TileSlope.on_bridge (h : TileSlope a D) (ha : ScaleRange a) {x : ℝ}
    (hx : x∈Icc a (1-a)) : primitive D x=bridge a x := by
  have he (y : ℝ) (hy : y∈uIcc a x) : HasDerivAt (bridge a) (D y) y := by
    rw [uIcc_of_le hx.1] at hy
    rw [h.gap y ⟨hy.1,hy.2.trans hx.2⟩]
    exact bridge_deriv ha y
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y (_ : y∈uIcc a x) => h.hasDeriv y) (h.cont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (h.cont.intervalIntegrable _ _),
    (bridge_ends ha).1,h.parabola ha le_rfl] at hf
  have hp := ha.pos
  rw [show a^2/a=a by field_simp] at hf
  exact (sub_left_inj.mp hf).symm

theorem TileSlope.tile (h : TileSlope a D) (ha : ScaleRange a) :
    ∀ x∈Icc (0:ℝ) 1, primitive D (transition a x)=(-a)*primitive D x := by
  let F := primitive D
  let E := fun x => F (transition a x)+a*F x
  have hE (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : HasDerivAt E 0 x := by
    have hd := ((h.hasDeriv _).comp x (transition_hasDerivAt a x)).add
      ((h.hasDeriv x).const_mul a)
    have he : D (transition a x)*(-2*a*x)+a*D x=0 := by
      rcases hx.1.eq_or_lt with rfl|hp
      · rw [h.tip 0 ha.pos.le]
        ring
      rw [h.chain x ⟨hp,hx.2⟩]
      field_simp
      ring
    rw [he] at hd
    exact hd
  have hc (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : E x=E 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=E) (f':=fun _ => (0:ℝ)) (a:=0) (b:=x)
      (fun y hy => hE y (by rw [uIcc_of_le hx.1] at hy; exact ⟨hy.1,hy.2.trans hx.2⟩))
      (continuous_const.intervalIntegrable _ _)
    simpa [sub_eq_zero] using hi.symm
  have hpeak : F 0=1 := by simp [F,primitive]
  have hend : F (1-a)=a^2 := (h.on_bridge ha ⟨by linarith only [ha.2],le_rfl⟩).trans
    (bridge_ends ha).2.1
  have he := hc 1 (by norm_num)
  simp only [E,transition,one_pow,mul_one,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero,
    hend,hpeak] at he
  have hk : (1-a)*(F 1+a)=0 := by linarith only [he]
  have h1 : F 1+a=0 := (mul_eq_zero.mp hk).resolve_left (by linarith only [ha.2])
  intro x hx
  have hv := hc x hx
  change F (transition a x)+a*F x=F (transition a 0)+a*F 0 at hv
  rw [show transition a 0=1 by simp [transition],hpeak,mul_one,h1] at hv
  exact (show F (transition a x)= -a*F x by linarith only [hv])

#print axioms TileSlope.hasDeriv
#print axioms TileSlope.smooth
#print axioms TileSlope.parabola
#print axioms TileSlope.on_bridge
#print axioms TileSlope.tile

end
end FeigenbaumSpatial
