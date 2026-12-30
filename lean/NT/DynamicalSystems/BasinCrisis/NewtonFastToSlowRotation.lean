import NT.DynamicalSystems.BasinCrisis.NewtonSlowPivotRotation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem retainedTopDifference_map {R s : ℝ} (h : s ≤ R)
    (B C : CoupledNewtonData (NewtonAnalytic R)) :
    retainedTopDifference (B.map (newtonRestrict h)) (C.map (newtonRestrict h)) =
      (retainedTopDifference B C).map (newtonRestrict h) := by
  cases B
  cases C
  simp [retainedTopDifference,CoupledNewtonData.map,map_sub]

private theorem neg_column_difference {s D : ℝ} {f g : NewtonAnalytic s}
    (h : ‖(f-g).val‖ ≤ D) : ‖(-f- -g).val‖ ≤ D := by
  change ‖-f.val- -g.val‖ ≤ _
  rw [show -f.val- -g.val = -(f.val-g.val) by ring,norm_neg]
  exact h

set_option maxHeartbeats 850000 in
/-- Carry the three actual expanding equations to the slow mean on a
smaller work strip. Restriction keeps the original two scalar values,
so the estimate compares the very same slow mean used by each solve. -/
theorem slow_pivot_rotation_from_fast_solves
    {R s α β b K D E A : ℝ} (hs : 0 < s) (h : s < R) (hb : 0 < b)
    (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M x0 xm xv y0 ym yv : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖) (hM : ∀ z, (5/2:ℝ) ≤ ‖M.val z‖)
    (hΔ : ‖(Λ-M).val‖ ≤ D)
    (hB : NewtonColumnsBound B K) (hC : NewtonColumnsBound C K)
    (hD : NewtonColumnsBound (retainedTopDifference B C) D)
    (hE : NewtonResidualsBound C E) (hA : NewtonResidualsBound (retainedTopDifference B C) A)
    (h0 : newtonFast α Λ x0 = B.fastRhs) (hm : newtonFast α Λ xm = -B.fm)
    (hv : newtonFast α Λ xv = -B.fv)
    (j0 : newtonFast β M y0 = C.fastRhs) (jm : newtonFast β M ym = -C.fm)
    (jv : newtonFast β M yv = -C.fv)
    (hpB : b ≤ ‖newtonMean (hs.trans h) (B.slowColumnM xm)‖)
    (hpC : b ≤ ‖newtonMean (hs.trans h) (C.slowColumnM ym)‖) :
    let S := B.reduceSlow (newtonMean (hs.trans h)) x0 xm xv
    let T := C.reduceSlow (newtonMean (hs.trans h)) y0 ym yv
    let X := (2/3)*(A+D*E+(E/((R-s)/2))*|α-β|)
    let Y := (2/3)*(D+D*K+(K/((R-s)/2))*|α-β|)
    let L := D+(K*Y+D*K)
    let P := A+(K*X+D*E)
    ‖(newtonRestrict h.le (B.slowColumnM xm-C.slowColumnM ym)).val‖ ≤ L ∧
    ‖S.m0-T.m0‖ ≤ P/b+((1+K)*E)*L/b^2 ∧
    ‖S.mv-T.mv‖ ≤ L/b+((1+K)*K)*L/b^2 := by
  let r := newtonRestrict h.le
  let mR := newtonMean (hs.trans h)
  let mS := newtonMean hs
  let X := (2/3)*(A+D*E+(E/((R-s)/2))*|α-β|)
  let Y := (2/3)*(D+D*K+(K/((R-s)/2))*|α-β|)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hΔ
  have hgap := (half_pos (sub_pos.mpr h)).le
  have old {f y : NewtonAnalytic R} {N : ℝ}
      (he : newtonFast β M y = f) (hf : ‖f.val‖ ≤ N) : ‖y.val‖ ≤ N :=
    ((newtonFast_solution_bound hM he).trans (mul_le_mul_of_nonneg_left hf (by norm_num))).trans
      (by nlinarith [(norm_nonneg _).trans hf])
  have hy₀ := old j0 hE.fast
  have hyₘ : ‖ym.val‖ ≤ K := old jm (by simpa only [Subalgebra.coe_neg,norm_neg] using hC.fm)
  have hyᵥ : ‖yv.val‖ ≤ K := old jv (by simpa only [Subalgebra.coe_neg,norm_neg] using hC.fv)
  have cmp {f g u v : NewtonAnalytic R} {N Q : ℝ}
      (hu : newtonFast α Λ u = f) (hv : newtonFast β M v = g)
      (hf : ‖(f-g).val‖ ≤ Q) (ho : ‖v.val‖ ≤ N) :
      ‖(r u-r v).val‖ ≤ (2/3)*(Q+D*N+(N/((R-s)/2))*|α-β|) := by
    rw [← map_sub]
    exact (newton_fast_inverse_rotation_variation h Λ M f g u v hΛ hu hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add hf (mul_le_mul hΔ ho (norm_nonneg _) hD₀))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ho hgap) (abs_nonneg _))) (by norm_num))
  have hx : ‖(r x0-r y0).val‖ ≤ X := cmp h0 j0 hA.fast hy₀
  have hxm : ‖(r xm-r ym).val‖ ≤ Y := cmp hm jm (neg_column_difference hD.fm) hyₘ
  have hxv : ‖(r xv-r yv).val‖ ≤ Y := cmp hv jv (neg_column_difference hD.fv) hyᵥ
  have hR (B : CoupledNewtonData (NewtonAnalytic R)) (f : NewtonAnalytic R) :
      (B.map r).slowColumnM (r f) = r (B.slowColumnM f) := by simp [CoupledNewtonData.map,slowColumnM]
  have hpB' : b ≤ ‖mS ((B.map r).slowColumnM (r xm))‖ := by
    rw [hR]
    exact hpB
  have hpC' : b ≤ ‖mS ((C.map r).slowColumnM (r ym))‖ := by
    rw [hR]
    exact hpC
  have hD' : NewtonColumnsBound (retainedTopDifference (B.map r) (C.map r)) D := by
    rw [retainedTopDifference_map]
    exact newtonColumnsBound_map hD _
  have hA' : NewtonResidualsBound (retainedTopDifference (B.map r) (C.map r)) A := by
    rw [retainedTopDifference_map]
    exact newtonResidualsBound_map hA _
  have hp := reduce_slow_pivot_rotation_variation hs hb (B.map r) (C.map r)
    (r x0) (r xm) (r xv) (r y0) (r ym) (r yv)
    (newtonColumnsBound_map hB _) (newtonColumnsBound_map hC _) hD' (newtonResidualsBound_map hE _) hA'
    ((newtonRestrict_val_norm_le _ _).trans hy₀) ((newtonRestrict_val_norm_le _ _).trans hyₘ)
    ((newtonRestrict_val_norm_le _ _).trans hyᵥ) hx hxm hxv hpB' hpC'
  change ‖((B.map r).slowColumnM (r xm)-(C.map r).slowColumnM (r ym)).val‖ ≤ _ ∧
    ‖((B.map r).reduceSlow mS (r x0) (r xm) (r xv)).m0-
      ((C.map r).reduceSlow mS (r y0) (r ym) (r yv)).m0‖ ≤ _ ∧
    ‖((B.map r).reduceSlow mS (r x0) (r xm) (r xv)).mv-
      ((C.map r).reduceSlow mS (r y0) (r ym) (r yv)).mv‖ ≤ _ at hp
  rw [hR,hR,← map_sub r,
    map_slow_reduction r B mR mS (fun _ => rfl),map_slow_reduction r C mR mS (fun _ => rfl)] at hp
  exact hp

#print axioms slow_pivot_rotation_from_fast_solves

end
end CoupledNewtonData
end BasinCrisis
