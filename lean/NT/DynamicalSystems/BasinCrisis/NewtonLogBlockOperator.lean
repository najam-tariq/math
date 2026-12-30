import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticAffineInverse
import NT.DynamicalSystems.BasinCrisis.SlowScaleNewton

namespace BasinCrisis

noncomputable section

def NormalBlock.stripValues {s : ℝ} (N : NormalBlock (NewtonAnalytic s)) : NormalBlock (StripFunction s) :=
  ⟨N.lam.val,N.b.val,N.c.val,N.a.val⟩

/-- One frozen analytic normal block and its actual slow graph. -/
structure NewtonSlowOperatorFrame (s α : ℝ) where
  N : NormalBlock (NewtonAnalytic s)
  P : NewtonAnalytic s
  L : ℝ
  large : 3 ≤ L
  near : NearStripNormal s N.stripValues L
  small : ‖P.val‖ ≤ 1/4
  graph : SlowGraphEquation α N.stripValues P.val

abbrev NewtonBlockIncrement (s : ℝ) :=
  NewtonAnalytic s × NewtonAnalytic s × NewtonAnalytic s × NewtonAnalytic s

def newtonIncrementBlock {s : ℝ} (H : NewtonBlockIncrement s) : NormalBlock (StripFunction s) :=
  ⟨H.1.val,H.2.1.val,H.2.2.1.val,H.2.2.2.val⟩

namespace NewtonSlowOperatorFrame

variable {s α : ℝ}

def qFast (F : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  F.N.lam - F.N.c * newtonShiftAlg s α F.P

def nSlow (F : NewtonSlowOperatorFrame s α) : NewtonAnalytic s := F.N.a + F.N.c * F.P

theorem fastLower (F : NewtonSlowOperatorFrame s α) (z : fourierStrip s) :
    (5/2 : ℝ) ≤ ‖F.qFast.val z‖ :=
  (slow_graph_triangularization F.large F.near F.small F.graph z).2.2

theorem slowNear (F : NewtonSlowOperatorFrame s α) (z : fourierStrip s) :
    ‖F.nSlow.val z - 1‖ ≤ 5/32 :=
  (slow_graph_triangularization F.large F.near F.small F.graph z).2.1

def invFast (F : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  newtonAnalyticReciprocal F.qFast (by norm_num) F.fastLower

def invSlow (F : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  newtonAnalyticReciprocal F.nSlow (by norm_num)
    (fun z => slow_multiplier_lower (F.slowNear z))

theorem coefBound (F : NewtonSlowOperatorFrame s α) : ‖(F.invFast * F.nSlow).val‖ ≤ 1/2 := by
  have hn : ‖F.nSlow.val‖ ≤ 37/32 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    have hh := norm_sub_norm_le (F.nSlow.val z) (1:ℂ)
    rw [norm_one] at hh
    linarith [F.slowNear z]
  have hInv : ‖F.invFast.val‖ ≤ (2/5 : ℝ) := by
    simpa [invFast] using newtonAnalyticReciprocal_bound F.qFast (by norm_num) F.fastLower
  change ‖F.invFast.val * F.nSlow.val‖ ≤ _
  exact ((norm_mul_le _ _).trans (mul_le_mul hInv hn (norm_nonneg _) (by norm_num))).trans (by norm_num)

private def lamProjection (s : ℝ) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s := LinearMap.fst ℂ _ _
private def bProjection (s : ℝ) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)
private def cProjection (s : ℝ) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))
private def aProjection (s : ℝ) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))

def force (F : NewtonSlowOperatorFrame s α) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  let P' := newtonShiftAlg s α F.P
  (LinearMap.mulLeft ℂ P').comp (aProjection s) - bProjection s -
    (LinearMap.mulLeft ℂ F.P).comp (lamProjection s) +
    (LinearMap.mulLeft ℂ (P'*F.P)).comp (cProjection s)

theorem force_apply (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s) :
    (F.force H).val = slowLinearForcing α (newtonIncrementBlock H) F.P.val := by
  ext z
  change (F.P.val (stripTranslation s α z))*H.2.2.2.val z - H.2.1.val z -
      F.P.val z*H.1.val z + (F.P.val (stripTranslation s α z)*F.P.val z)*H.2.2.1.val z =
    H.2.2.2.val z*(F.P.val (stripTranslation s α z)) - H.2.1.val z -
      H.1.val z*F.P.val z + H.2.2.1.val z*(F.P.val (stripTranslation s α z))*F.P.val z
  ring

/-- The linear slow slope response is an actual linear map. Its
analytic inverse stays on the original strip. -/
def slopeResponse (F : NewtonSlowOperatorFrame s α) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  (newtonAnalyticAffineInverse α (F.invFast*F.nSlow) F.coefBound).comp
    ((LinearMap.mulLeft ℂ F.invFast).comp F.force)

theorem slopeResponse_equation (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s) :
    SlowLinearEquation α F.N.stripValues (newtonIncrementBlock H) F.P.val (F.slopeResponse H).val := by
  intro z
  let D := F.qFast.val z
  let n := F.nSlow.val z
  let V := F.slopeResponse H
  let w := stripTranslation s α z
  have he := newtonAnalyticAffineInverse_equation α (F.invFast*F.nSlow) F.coefBound (F.invFast*F.force H)
  have hp := congrArg (fun g : NewtonAnalytic s => g.val z) he
  change V.val z - (D⁻¹*n)*V.val w = D⁻¹*(F.force H).val z at hp
  have hn : D ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 5/2).trans_le (F.fastLower z))
  have heq := congrArg (fun y : ℂ => D*y) hp
  simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] at heq
  rw [F.force_apply] at heq
  exact heq

theorem slopeResponse_bound (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s)
    {d : ℝ} (hH : NormalBlockBound (newtonIncrementBlock H) d) :
    ‖(F.slopeResponse H).val‖ ≤ (5/4)*d := by
  have hin : ‖F.invFast.val‖ ≤ (2/5 : ℝ) := by
    simpa [invFast] using newtonAnalyticReciprocal_bound F.qFast (by norm_num) F.fastLower
  have hfo : ‖(F.force H).val‖ ≤ (25/16)*d := by
    rw [F.force_apply]
    exact norm_slowLinearForcing hH F.small
  have hprod : ‖(F.invFast * F.force H).val‖ ≤ (2/5)*((25/16)*d) :=
    (norm_mul_le _ _).trans (mul_le_mul hin hfo (norm_nonneg _) (by norm_num))
  have hfirst : ‖(F.slopeResponse H).val‖ ≤ 2*‖(F.invFast*F.force H).val‖ :=
    newtonAnalyticAffineInverse_bound α (F.invFast*F.nSlow) F.coefBound _
  exact (hfirst.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))).trans_eq (by ring)

/-- The logarithmic response used in the scale row of the coupled
Newton system, including the solved slow-slope variation. -/
def logBlockResponse (F : NewtonSlowOperatorFrame s α) : NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.mulLeft ℂ F.invSlow).comp
    (aProjection s + (LinearMap.mulLeft ℂ F.P).comp (cProjection s) +
      (LinearMap.mulLeft ℂ F.N.c).comp F.slopeResponse)

theorem logBlockResponse_apply (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s) :
    (F.logBlockResponse H).val =
      stripSlowLogVariation F.nSlow.val
        (slowMultiplierLinearVariation F.N.stripValues (newtonIncrementBlock H) F.P.val
          (F.slopeResponse H).val) F.slowNear := by
  ext z
  change (F.nSlow.val z)⁻¹ *
    (H.2.2.2.val z + F.P.val z * H.2.2.1.val z + F.N.c.val z * (F.slopeResponse H).val z) =
    (F.nSlow.val z)⁻¹ *
    (H.2.2.2.val z + H.2.2.1.val z * F.P.val z + F.N.c.val z * (F.slopeResponse H).val z)
  ring

theorem logBlockResponse_bound (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s)
    {d : ℝ} (hH : NormalBlockBound (newtonIncrementBlock H) d) :
    ‖(F.logBlockResponse H).val‖ ≤ (5/3)*d := by
  have hin : ‖F.invSlow.val‖ ≤ (32/27 : ℝ) := by
    simpa [invSlow] using newtonAnalyticReciprocal_bound F.nSlow (by norm_num)
      (fun z => slow_multiplier_lower (F.slowNear z))
  have hc : ‖F.N.c.val‖ ≤ 1/8 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun z => (F.near z).c
  have hmul {a b : StripFunction s} {r t : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ t) :
      ‖a*b‖ ≤ r*t := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have hp : ‖F.P.val*H.2.2.1.val‖ ≤ (1/4)*d := hmul F.small hH.c
  have hv : ‖F.N.c.val*(F.slopeResponse H).val‖ ≤ (1/8)*((5/4)*d) :=
    hmul hc (F.slopeResponse_bound H hH)
  have hf : ‖H.2.2.2.val + F.P.val*H.2.2.1.val + F.N.c.val*(F.slopeResponse H).val‖ ≤ (45/32)*d :=
    (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hH.a hp)) hv).trans_eq (by ring))
  change ‖F.invSlow.val*(H.2.2.2.val+F.P.val*H.2.2.1.val+F.N.c.val*(F.slopeResponse H).val)‖ ≤ _
  exact (hmul hin hf).trans_eq (by ring)

#print axioms slopeResponse_equation
#print axioms slopeResponse_bound
#print axioms logBlockResponse_apply
#print axioms logBlockResponse_bound

end NewtonSlowOperatorFrame
end
end BasinCrisis
