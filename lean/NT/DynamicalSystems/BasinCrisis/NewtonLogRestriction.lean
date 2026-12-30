import NT.DynamicalSystems.BasinCrisis.NewtonLogBlockOperator
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonBudget

namespace BasinCrisis

noncomputable section

private theorem newtonAffine_slow_equiv {s α : ℝ} (F : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) (V : NewtonAnalytic s)
    (he : SlowLinearEquation α F.N.stripValues (newtonIncrementBlock H) F.P.val V.val) :
    newtonAnalyticAffineOp α (F.invFast*F.nSlow) V = F.invFast*F.force H := by
  apply Subtype.ext
  ext z
  let D := F.qFast.val z
  let n := F.nSlow.val z
  let w := stripTranslation s α z
  have hh := he z
  change D*V.val z-n*V.val w = slowLinearForcing α (newtonIncrementBlock H) F.P.val z at hh
  rw [← F.force_apply H] at hh
  have hD : D ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<5/2).trans_le (F.fastLower z))
  have h := congrArg (fun wz : ℂ => D⁻¹*wz) hh
  change V.val z - (D⁻¹*n)*V.val w = D⁻¹*(F.force H).val z
  simpa only [mul_sub, ← mul_assoc, inv_mul_cancel₀ hD, one_mul] using h

/-- The slope derivative is uniquely determined by its bounded
analytic equation on a given strip. It has no constant ambiguity. -/
theorem NewtonSlowOperatorFrame.slopeResponse_unique {s α : ℝ} (F : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) (V : NewtonAnalytic s)
    (he : SlowLinearEquation α F.N.stripValues (newtonIncrementBlock H) F.P.val V.val) :
    V = F.slopeResponse H := by
  apply (newtonAnalyticAffineOp_bijective α (F.invFast*F.nSlow) F.coefBound).1
  rw [newtonAffine_slow_equiv F H V he,
    newtonAffine_slow_equiv F H _ (F.slopeResponse_equation H)]

def newtonNormalRestrict {R s : ℝ} (h : s ≤ R) (N : NormalBlock (NewtonAnalytic R)) :
    NormalBlock (NewtonAnalytic s) :=
  ⟨newtonRestrict h N.lam,newtonRestrict h N.b,newtonRestrict h N.c,newtonRestrict h N.a⟩

def NewtonSlowOperatorFrame.restrict {R s α : ℝ} (F : NewtonSlowOperatorFrame R α) (h : s ≤ R) :
    NewtonSlowOperatorFrame s α where
  N := newtonNormalRestrict h F.N
  P := newtonRestrict h F.P
  L := F.L
  large := F.large
  near z := F.near (stripInclusion h z)
  small := (CoupledNewtonData.newtonRestrict_val_norm_le h _).trans F.small
  graph z := F.graph (stripInclusion h z)

def newtonBlockIncrementRestrict {R s : ℝ} (h : s ≤ R) (H : NewtonBlockIncrement R) :
    NewtonBlockIncrement s :=
  (newtonRestrict h H.1,newtonRestrict h H.2.1,newtonRestrict h H.2.2.1,newtonRestrict h H.2.2.2)

theorem NewtonSlowOperatorFrame.slopeResponse_restrict {R s α : ℝ}
    (F : NewtonSlowOperatorFrame R α) (h : s ≤ R) (H : NewtonBlockIncrement R) :
    (F.restrict h).slopeResponse (newtonBlockIncrementRestrict h H) = newtonRestrict h (F.slopeResponse H) := by
  symm
  apply (F.restrict h).slopeResponse_unique
  intro z
  exact F.slopeResponse_equation H (stripInclusion h z)

/-- Restricting both the frozen analytic block and its predicted
direction preserves the actual log response. -/
theorem NewtonSlowOperatorFrame.logBlockResponse_restrict {R s α : ℝ}
    (F : NewtonSlowOperatorFrame R α) (h : s ≤ R) (H : NewtonBlockIncrement R) :
    (F.restrict h).logBlockResponse (newtonBlockIncrementRestrict h H) =
      newtonRestrict h (F.logBlockResponse H) := by
  apply Subtype.ext
  ext z
  have hV := congrArg (fun f : NewtonAnalytic s => f.val z) (F.slopeResponse_restrict h H)
  have hEq (F : NewtonSlowOperatorFrame R α) (H : NewtonBlockIncrement R) (z : fourierStrip R) :
      (F.logBlockResponse H).val z =
        (F.nSlow.val z)⁻¹ *
          (H.2.2.2.val z+F.P.val z*H.2.2.1.val z+F.N.c.val z*(F.slopeResponse H).val z) := rfl
  have hLeft :
      ((F.restrict h).logBlockResponse (newtonBlockIncrementRestrict h H)).val z =
        (F.nSlow.val (stripInclusion h z))⁻¹ *
          (H.2.2.2.val (stripInclusion h z)+F.P.val (stripInclusion h z)*H.2.2.1.val (stripInclusion h z)+
            F.N.c.val (stripInclusion h z)*((F.restrict h).slopeResponse (newtonBlockIncrementRestrict h H)).val z) := rfl
  change ((F.restrict h).slopeResponse (newtonBlockIncrementRestrict h H)).val z =
    (F.slopeResponse H).val (stripInclusion h z) at hV
  rw [hLeft,hV]
  exact (hEq F H (stripInclusion h z)).symm

theorem NewtonSlowOperatorFrame.logBlockResponse_mean_restrict {R s α : ℝ}
    (F : NewtonSlowOperatorFrame R α) (h : s ≤ R) (hs : 0 < s) (H : NewtonBlockIncrement R) :
    newtonMean hs ((F.restrict h).logBlockResponse (newtonBlockIncrementRestrict h H)) =
      newtonMean (hs.trans_le h) (F.logBlockResponse H) := by
  rw [F.logBlockResponse_restrict h H,newtonRestrict_mean]

#print axioms NewtonSlowOperatorFrame.slopeResponse_unique
#print axioms NewtonSlowOperatorFrame.slopeResponse_restrict
#print axioms NewtonSlowOperatorFrame.logBlockResponse_restrict
#print axioms NewtonSlowOperatorFrame.logBlockResponse_mean_restrict

end
end BasinCrisis
