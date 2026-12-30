import NT.DynamicalSystems.BasinCrisis.NewtonSlowRotationBounds
import NT.DynamicalSystems.BasinCrisis.NewtonLogRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonNormalBlockLimit

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Norm estimate for a product of two varying strip functions. -/
theorem strip_product_difference {s A B X Y : ℝ} {a b c e : StripFunction s}
    (ha : ‖a‖ ≤ A) (he : ‖e‖ ≤ B) (hx : ‖a-c‖ ≤ X) (hy : ‖b-e‖ ≤ Y) :
    ‖a*b-c*e‖ ≤ A*Y+X*B := by
  rw [show a*b-c*e = a*(b-e)+(a-c)*e by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha)))
    ((norm_mul_le _ _).trans (mul_le_mul hx he (norm_nonneg _) ((norm_nonneg _).trans hx))))

theorem NewtonNormalDifferenceBound.mono {s V W : ℝ} {N M : NormalBlock (NewtonAnalytic s)}
    (h : NewtonNormalDifferenceBound N M V) (hle : V ≤ W) :
    NewtonNormalDifferenceBound N M W :=
  ⟨h.lam.trans hle,h.b.trans hle,h.c.trans hle,h.a.trans hle⟩

theorem NewtonNormalDifferenceBound.restrict {R s V : ℝ} {N M : NormalBlock (NewtonAnalytic R)}
    (h : NewtonNormalDifferenceBound N M V) (r : s ≤ R) :
    NewtonNormalDifferenceBound (newtonNormalRestrict r N) (newtonNormalRestrict r M) V := by
  have entry (a b : NewtonAnalytic R) (hab : ‖(a-b).val‖ ≤ V) :
      ‖(newtonRestrict r a-newtonRestrict r b).val‖ ≤ V := by
    rw [← map_sub]
    exact (newtonRestrict_val_norm_le r _).trans hab
  exact ⟨entry _ _ h.lam,entry _ _ h.b,entry _ _ h.c,entry _ _ h.a⟩

/-- The inputs needed to compare the two actual log-response operators
on a single work strip. The previous width supplies the phase-shift gap. -/
structure NewtonLogRotationInputs {s α β : ℝ} (F : NewtonSlowOperatorFrame s α)
    (G : NewtonSlowOperatorFrame s β) (V : ℝ) : Prop where
  normal : NewtonNormalDifferenceBound F.N G.N V
  slope : ‖(F.P-G.P).val‖ ≤ 2*V
  shifted : ‖(newtonShiftAlg s α F.P-newtonShiftAlg s β G.P).val‖ ≤ 2*V

theorem NewtonLogRotationInputs.restrict {R s α β V : ℝ} {F : NewtonSlowOperatorFrame R α}
    {G : NewtonSlowOperatorFrame R β} (h : NewtonLogRotationInputs F G V) (r : s ≤ R) :
    NewtonLogRotationInputs (F.restrict r) (G.restrict r) V := by
  refine ⟨h.normal.restrict r,?_,?_⟩
  · change ‖(newtonRestrict r F.P-newtonRestrict r G.P).val‖ ≤ _
    rw [← map_sub]
    exact (newtonRestrict_val_norm_le r _).trans h.slope
  · exact (newtonRestrict_val_norm_le r
      (newtonShiftAlg R α F.P-newtonShiftAlg R β G.P)).trans h.shifted

theorem slow_log_inputs_rotation {R s α β D : ℝ} (h : s < R)
    (F : NewtonSlowOperatorFrame R α) (G : NewtonSlowOperatorFrame R β) (hL : G.L = F.L)
    (hD : NewtonNormalDifferenceBound F.N G.N D) :
    NewtonLogRotationInputs (F.restrict h.le) (G.restrict h.le)
      (D+‖G.P.val‖/((R-s)/2)*|α-β|) := by
  let S := ‖G.P.val‖/((R-s)/2)*|α-β|
  let r := newtonRestrict h.le
  have hs : 0 ≤ S := by have hg := half_pos (sub_pos.mpr h); unfold S; positivity
  have hp := slow_graph_rotation_variation h F G hL hD
  change ‖(r (F.P-G.P)).val‖ ≤ 2*D+S at hp
  refine ⟨(hD.restrict h.le).mono (by change D ≤ D+S; linarith),?_,?_⟩
  · change ‖(r F.P-r G.P).val‖ ≤ 2*(D+S)
    rw [← map_sub r]
    exact hp.trans (by linarith)
  · change ‖(r (newtonShiftAlg R α F.P-newtonShiftAlg R β G.P)).val‖ ≤ 2*(D+S)
    have he : r (newtonShiftAlg R α F.P-newtonShiftAlg R β G.P) =
        newtonShiftAlg s α (r (F.P-G.P)) +
        r (newtonShiftAlg R α G.P-newtonShiftAlg R β G.P) := by
      change r (newtonShiftAlg R α F.P-newtonShiftAlg R β G.P) =
        r (newtonShiftAlg R α (F.P-G.P)) +
        r (newtonShiftAlg R α G.P-newtonShiftAlg R β G.P)
      simp only [map_sub]
      abel
    rw [he]
    have ha : ‖(newtonShiftAlg s α (r (F.P-G.P))).val‖ ≤ 2*D+S :=
      (stripShift_norm_le α _).trans hp
    have hb : ‖(r (newtonShiftAlg R α G.P-newtonShiftAlg R β G.P)).val‖ ≤ S :=
      newton_restricted_shift_variation h α β G.P
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans (by linarith))

theorem NewtonSlowOperatorFrame_c_bound {s α : ℝ} (F : NewtonSlowOperatorFrame s α) :
    ‖F.N.c.val‖ ≤ 1/8 :=
  (BoundedContinuousFunction.norm_le (by norm_num)).2 fun z => (F.near z).c

theorem NewtonLogRotationInputs.multipliers {s α β V : ℝ} {F : NewtonSlowOperatorFrame s α}
    {G : NewtonSlowOperatorFrame s β} (h : NewtonLogRotationInputs F G V) :
    ‖(F.qFast-G.qFast).val‖ ≤ 2*V ∧ ‖(F.nSlow-G.nSlow).val‖ ≤ 2*V := by
  have hc := NewtonSlowOperatorFrame_c_bound F
  have hv := h.normal.nonneg
  have term {P Q : StripFunction s} (hq : ‖Q‖ ≤ 1/4) (hp : ‖P-Q‖ ≤ 2*V) :
      ‖F.N.c.val*P-G.N.c.val*Q‖ ≤ (1/2)*V :=
    (strip_product_difference hc hq h.normal.c hp).trans (by ring_nf; rfl)
  have ha := term G.small h.slope
  have hb := term ((stripShift_norm_le β _).trans G.small) h.shifted
  constructor
  · change ‖F.N.lam.val-F.N.c.val*stripShift α F.P.val -
        (G.N.lam.val-G.N.c.val*stripShift β G.P.val)‖ ≤ _
    rw [show F.N.lam.val-F.N.c.val*stripShift α F.P.val -
        (G.N.lam.val-G.N.c.val*stripShift β G.P.val) =
      (F.N.lam.val-G.N.lam.val)-(F.N.c.val*stripShift α F.P.val-G.N.c.val*stripShift β G.P.val)
      by ring]
    exact (norm_sub_le _ _).trans ((add_le_add h.normal.lam hb).trans (by linarith))
  · change ‖F.N.a.val+F.N.c.val*F.P.val-(G.N.a.val+G.N.c.val*G.P.val)‖ ≤ _
    rw [show F.N.a.val+F.N.c.val*F.P.val-(G.N.a.val+G.N.c.val*G.P.val) =
      (F.N.a.val-G.N.a.val)+(F.N.c.val*F.P.val-G.N.c.val*G.P.val) by ring]
    exact (norm_add_le _ _).trans ((add_le_add h.normal.a ha).trans (by linarith))

private theorem strip_reciprocal_difference {s V : ℝ} {f g u v : NewtonAnalytic s}
    (hf : ∀ z, (1/2:ℝ) ≤ ‖f.val z‖) (hg : ∀ z, (1/2:ℝ) ≤ ‖g.val z‖)
    (hu : ∀ z, u.val z = (f.val z)⁻¹) (hv : ∀ z, v.val z = (g.val z)⁻¹)
    (hd : ‖(f-g).val‖ ≤ 2*V) :
    ‖(u-v).val‖ ≤ 8*V := by
  have hu' : u.val = stripReciprocal f.val (by norm_num) hf := by
    ext z
    exact hu z
  have hv' : v.val = stripReciprocal g.val (by norm_num) hg := by
    ext z
    exact hv z
  change ‖u.val-v.val‖ ≤ _
  rw [hu',hv']
  exact (stripReciprocal_diff_le_four f.val g.val hf hg).trans
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem NewtonLogRotationInputs.inverse_multipliers {s α β V : ℝ}
    {F : NewtonSlowOperatorFrame s α} {G : NewtonSlowOperatorFrame s β}
    (h : NewtonLogRotationInputs F G V) :
    ‖(F.invFast-G.invFast).val‖ ≤ 8*V ∧ ‖(F.invSlow-G.invSlow).val‖ ≤ 8*V := by
  exact ⟨strip_reciprocal_difference
      (fun z => (by norm_num : (1/2:ℝ) ≤ 5/2).trans (F.fastLower z))
      (fun z => (by norm_num : (1/2:ℝ) ≤ 5/2).trans (G.fastLower z))
      (fun _ => rfl) (fun _ => rfl) h.multipliers.1,
    strip_reciprocal_difference
      (fun z => (by norm_num : (1/2:ℝ) ≤ 27/32).trans (slow_multiplier_lower (F.slowNear z)))
      (fun z => (by norm_num : (1/2:ℝ) ≤ 27/32).trans (slow_multiplier_lower (G.slowNear z)))
      (fun _ => rfl) (fun _ => rfl) h.multipliers.2⟩

theorem newtonInvFast_norm_le_two {s α : ℝ} (F : NewtonSlowOperatorFrame s α) :
    ‖F.invFast.val‖ ≤ 2 :=
  (newtonAnalyticReciprocal_bound F.qFast (by norm_num) F.fastLower).trans (by norm_num)

theorem newtonInvSlow_norm_le_two {s α : ℝ} (F : NewtonSlowOperatorFrame s α) :
    ‖F.invSlow.val‖ ≤ 2 :=
  (newtonAnalyticReciprocal_bound F.nSlow (by norm_num)
    (fun z => slow_multiplier_lower (F.slowNear z))).trans (by norm_num)

theorem NewtonLogRotationInputs.affine_coefficient {s α β V : ℝ}
    {F : NewtonSlowOperatorFrame s α} {G : NewtonSlowOperatorFrame s β}
    (h : NewtonLogRotationInputs F G V) :
    ‖(F.invFast*F.nSlow-G.invFast*G.nSlow).val‖ ≤ 20*V := by
  have hg : ‖G.nSlow.val‖ ≤ 2 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    have hz := norm_sub_norm_le (G.nSlow.val z) (1:ℂ)
    rw [norm_one] at hz
    linarith [G.slowNear z]
  exact (strip_product_difference (newtonInvFast_norm_le_two F) hg
    h.inverse_multipliers.1 h.multipliers.2).trans (by ring_nf; rfl)

#print axioms slow_log_inputs_rotation
#print axioms NewtonLogRotationInputs.inverse_multipliers
#print axioms NewtonLogRotationInputs.affine_coefficient

end
end CoupledNewtonData
end BasinCrisis
