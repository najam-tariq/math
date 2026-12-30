import NT.DynamicalSystems.BasinCrisis.NewtonRotationInverseBounds
import NT.DynamicalSystems.BasinCrisis.NewtonScaleLimitContinuity

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- All four entries of a change in the actual holomorphic normal
block are measured on the wider strip. -/
structure NewtonNormalDifferenceBound {R : ℝ} (N M : NormalBlock (NewtonAnalytic R)) (D : ℝ) : Prop where
  lam : ‖(N.lam-M.lam).val‖ ≤ D
  b : ‖(N.b-M.b).val‖ ≤ D
  c : ‖(N.c-M.c).val‖ ≤ D
  a : ‖(N.a-M.a).val‖ ≤ D

namespace NewtonNormalDifferenceBound

variable {R : ℝ} {N M : NormalBlock (NewtonAnalytic R)} {D : ℝ}

theorem nonneg (hD : NewtonNormalDifferenceBound N M D) : 0 ≤ D := (norm_nonneg _).trans hD.lam

end NewtonNormalDifferenceBound

/-- The contracting projective equation compares its actual
normalized graphs at two angles. Only the translation of the old
graph costs a narrower strip. -/
theorem slow_graph_rotation_variation {R s α β D : ℝ} (h : s < R)
    (F : NewtonSlowOperatorFrame R α) (G : NewtonSlowOperatorFrame R β) (hL : G.L = F.L)
    (hD : NewtonNormalDifferenceBound F.N G.N D) :
    ‖(newtonRestrict h.le (F.P-G.P)).val‖ ≤
      2*D + (‖G.P.val‖/((R-s)/2))*|α-β| := by
  let r := newtonRestrict h.le
  let S := (‖G.P.val‖/((R-s)/2))*|α-β|
  let B := ‖(r (F.P-G.P)).val‖
  have hS : 0 ≤ S := by unfold S; have h := half_pos (sub_pos.mpr h); positivity
  have hG : NearStripNormal R G.N.stripValues F.L := hL ▸ G.near
  have hsum : B ≤ (1/2:ℝ)*(B+S)+D := by
    apply (BoundedContinuousFunction.norm_le (by have hd := hD.nonneg; positivity)).2
    intro z
    let w := stripInclusion h.le z
    let pa := F.P.val (stripTranslation R α w)
    let qa := G.P.val (stripTranslation R α w)
    let qb := G.P.val (stripTranslation R β w)
    let N := stripNormalAt F.N.stripValues w
    let M := stripNormalAt G.N.stripValues w
    have hpa : ‖pa‖ ≤ 1/4 := (F.P.val.norm_coe_le_norm _).trans F.small
    have hqb : ‖qb‖ ≤ 1/4 := (G.P.val.norm_coe_le_norm _).trans G.small
    have hPα : ‖pa-qa‖ ≤ B := ((r (F.P-G.P)).val.norm_coe_le_norm (stripTranslation s α z))
    have hShift : ‖qa-qb‖ ≤ S :=
      ((r (newtonShiftAlg R α G.P-newtonShiftAlg R β G.P)).val.norm_coe_le_norm z).trans
        (newton_restricted_shift_variation h α β G.P)
    have hu : ‖pa-qb‖ ≤ B+S := by
      rw [show pa-qb=(pa-qa)+(qa-qb) by ring]
      exact (norm_add_le _ _).trans (add_le_add hPα hShift)
    have hpoint (f g : NewtonAnalytic R) (hf : ‖(f-g).val‖ ≤ D) : ‖f.val w-g.val w‖ ≤ D :=
      ((f-g).val.norm_coe_le_norm w).trans hf
    have hContr := slow_projective_contract F.large (F.near w) hpa hqb
    have hentry := slow_projective_block_variation F.large (F.near w) (hG w) hD.nonneg
      (hpoint _ _ hD.lam) (hpoint _ _ hD.b) (hpoint _ _ hD.c) (hpoint _ _ hD.a) hqb
    change ‖F.P.val w-G.P.val w‖ ≤ _
    rw [F.graph w,G.graph w]
    change ‖slowProjective N pa-slowProjective M qb‖ ≤ _
    rw [show slowProjective N pa-slowProjective M qb =
      (slowProjective N pa-slowProjective N qb)+(slowProjective N qb-slowProjective M qb) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      (hContr.trans (mul_le_mul_of_nonneg_left hu (by norm_num))) hentry)
  change B ≤ 2*D+S
  linarith

/-- The actual slow multiplier changes with both the frozen block
and its normalized graph, using the same widths as the graph estimate. -/
theorem slow_multiplier_rotation_variation {R s α β D : ℝ} (h : s < R)
    (F : NewtonSlowOperatorFrame R α) (G : NewtonSlowOperatorFrame R β) (hL : G.L = F.L)
    (hD : NewtonNormalDifferenceBound F.N G.N D) :
    ‖(newtonRestrict h.le (F.nSlow-G.nSlow)).val‖ ≤
      (5/4)*D+(1/8)*(2*D+(‖G.P.val‖/((R-s)/2))*|α-β|) := by
  let r := newtonRestrict h.le
  have hc : ‖F.N.c.val‖ ≤ 1/8 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 (fun z => (F.near z).c)
  have hQ := (newtonRestrict_val_norm_le h.le G.P).trans G.small
  have hp := slow_graph_rotation_variation h F G hL hD
  have h1 : ‖(r F.N.c*r (F.P-G.P)).val‖ ≤
      (1/8)*(2*D+(‖G.P.val‖/((R-s)/2))*|α-β|) :=
    (norm_mul_le _ _).trans (mul_le_mul ((newtonRestrict_val_norm_le h.le _).trans hc)
      hp (norm_nonneg _) (by norm_num))
  have h2 : ‖(r (F.N.c-G.N.c)*r G.P).val‖ ≤ D*(1/4) :=
    (norm_mul_le _ _).trans (mul_le_mul ((newtonRestrict_val_norm_le h.le _).trans hD.c)
      hQ (norm_nonneg _) hD.nonneg)
  have hn : r (F.nSlow-G.nSlow) =
      r (F.N.a-G.N.a)+r F.N.c*r (F.P-G.P)+r (F.N.c-G.N.c)*r G.P := by
    unfold NewtonSlowOperatorFrame.nSlow
    simp only [map_add,map_sub,map_mul]
    ring
  rw [hn]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((newtonRestrict_val_norm_le h.le _).trans hD.a) h1)) h2).trans_eq (by ring))

/-- The logarithmic scale residual has the same two-angle control,
including both changes of scale and translation of the old scale. -/
theorem slow_scale_residual_rotation_variation {R s α β D : ℝ} (h : s < R)
    (F : NewtonSlowOperatorFrame R α) (G : NewtonSlowOperatorFrame R β) (hL : G.L = F.L)
    (hD : NewtonNormalDifferenceBound F.N G.N D) (u v : NewtonAnalytic R) :
    ‖(newtonRestrict h.le (newtonSampleScaleDefect F u-newtonSampleScaleDefect G v)).val‖ ≤
      2*((5/4)*D+(1/8)*(2*D+(‖G.P.val‖/((R-s)/2))*|α-β|)) +
        2*‖(u-v).val‖+(‖v.val‖/((R-s)/2))*|α-β| := by
  let r := newtonRestrict h.le
  let A := newtonShiftAlg R α
  let B := newtonShiftAlg R β
  let d := r (F.nSlow-G.nSlow)
  have hd := slow_multiplier_rotation_variation h F G hL hD
  have hshift := newton_restricted_shift_variation h α β v
  have hS : 0 ≤ (‖v.val‖/((R-s)/2))*|α-β| := by
    have h := half_pos (sub_pos.mpr h)
    positivity
  have hd₀ := (norm_nonneg _).trans hd
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  let w := stripInclusion h.le z
  have hlog := (near_one_log_lipschitz (F.slowNear w) (G.slowNear w)).trans
    (mul_le_mul_of_nonneg_left ((d.val.norm_coe_le_norm z).trans hd) (by norm_num))
  have hraw : ‖u.val w-v.val w‖ ≤ ‖(u-v).val‖ := (u-v).val.norm_coe_le_norm w
  have hShiftU : ‖(A u).val w-(B v).val w‖ ≤ ‖(u-v).val‖+(‖v.val‖/((R-s)/2))*|α-β| := by
    have ha : ‖(A (u-v)).val w‖ ≤ ‖(u-v).val‖ := (u-v).val.norm_coe_le_norm (stripTranslation R α w)
    have hb : ‖(A v).val w-(B v).val w‖ ≤ (‖v.val‖/((R-s)/2))*|α-β| :=
      ((r (A v-B v)).val.norm_coe_le_norm z).trans hshift
    have he : (A u).val w-(B v).val w =
        (A (u-v)).val w+((A v).val w-(B v).val w) := by
      rw [map_sub A]
      change (A u).val w-(B v).val w = (A u).val w-(A v).val w+((A v).val w-(B v).val w)
      ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  change ‖(newtonSampleScaleDefect F u).val w-(newtonSampleScaleDefect G v).val w‖ ≤ _
  rw [newtonSampleScaleDefect_eval,newtonSampleScaleDefect_eval]
  change ‖(Complex.log (F.nSlow.val w)+u.val w-(A u).val w)-
    (Complex.log (G.nSlow.val w)+v.val w-(B v).val w)‖ ≤ _
  rw [show (Complex.log (F.nSlow.val w)+u.val w-(A u).val w)-
    (Complex.log (G.nSlow.val w)+v.val w-(B v).val w) =
    ((Complex.log (F.nSlow.val w)-Complex.log (G.nSlow.val w))+(u.val w-v.val w))-
      ((A u).val w-(B v).val w) by ring]
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hlog hraw)) hShiftU).trans_eq (by ring))

#print axioms slow_graph_rotation_variation
#print axioms slow_multiplier_rotation_variation
#print axioms slow_scale_residual_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
