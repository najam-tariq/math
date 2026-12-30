import NT.DynamicalSystems.BasinCrisis.NewtonRealUpdate

namespace BasinCrisis

open scoped ComplexConjugate
noncomputable section

structure NewtonNormalReal {s : ℝ} (N : NormalBlock (NewtonAnalytic s)) : Prop where
  lam : NewtonStripReal N.lam
  b : NewtonStripReal N.b
  c : NewtonStripReal N.c
  a : NewtonStripReal N.a

private theorem real_eval {s : ℝ} {f : NewtonAnalytic s} (hf : NewtonStripReal f)
    (z : fourierStrip s) : conj (f.val (newtonConjPoint s z)) = f.val z :=
  congrArg (fun g : NewtonAnalytic s => g.val z) hf

namespace NewtonSlowOperatorFrame

variable {s α : ℝ}

theorem slope_real (F : NewtonSlowOperatorFrame s α) (hN : NewtonNormalReal F.N) :
    NewtonStripReal F.P := by
  obtain ⟨P,_,huniq⟩ := holomorphic_slow_graph α F.N.stripValues F.large F.near
    ⟨F.N.lam.property.1,F.N.b.property.1,F.N.c.property.1,F.N.a.property.1⟩
  have hp := huniq F.P.val ⟨F.small,F.P.property.1,F.graph⟩
  have hr : SlowGraphEquation α F.N.stripValues (newtonReflect F.P).val := by
    intro z
    have h := congrArg conj (F.graph (newtonConjPoint s z))
    simp only [slowProjective,slowNumerator,fastQuotient,stripNormalAt,NormalBlock.stripValues,
      map_div₀,map_sub,map_mul,real_eval hN.lam,real_eval hN.b,real_eval hN.c,real_eval hN.a,
      ← newtonConjPoint_shift] at h
    exact h
  have hpr := huniq (newtonReflect F.P).val
    ⟨(newtonReflect_norm F.P).trans_le F.small,(newtonReflect F.P).property.1,hr⟩
  exact Subtype.ext (hpr.trans hp.symm)

theorem multiplier_real (F : NewtonSlowOperatorFrame s α) (hN : NewtonNormalReal F.N) :
    NewtonStripReal F.nSlow :=
  newtonStripReal_add hN.a (newtonStripReal_mul hN.c (F.slope_real hN))

theorem fastQuotient_real (F : NewtonSlowOperatorFrame s α) (hN : NewtonNormalReal F.N) :
    NewtonStripReal F.qFast := by
  have hP : newtonReflect F.P = F.P := F.slope_real hN
  have hc : newtonReflect F.N.c = F.N.c := hN.c
  have hl : newtonReflect F.N.lam = F.N.lam := hN.lam
  unfold NewtonStripReal qFast
  rw [newtonReflect_sub,newtonReflect_mul,newtonReflect_shift,hP,hc,hl]

end NewtonSlowOperatorFrame

theorem newtonReciprocal_real {s d : ℝ} {f : NewtonAnalytic s} (hr : NewtonStripReal f)
    (hd : 0 < d) (h : ∀ z, d ≤ ‖f.val z‖) : NewtonStripReal (newtonAnalyticReciprocal f hd h) := by
  unfold NewtonStripReal
  apply Subtype.ext
  ext z
  change conj ((newtonAnalyticReciprocal f hd h).val (newtonConjPoint s z)) = _
  rw [newtonAnalyticReciprocal_apply,newtonAnalyticReciprocal_apply,map_inv₀,real_eval hr]

theorem newtonReflect_affineInverse {s α : ℝ} {a : NewtonAnalytic s}
    (ha : ‖a.val‖ ≤ 1/2) (hr : NewtonStripReal a) (b : NewtonAnalytic s) :
    newtonAnalyticAffineInverse α a ha (newtonReflect b) =
      newtonReflect (newtonAnalyticAffineInverse α a ha b) := by
  have hcomm (f : NewtonAnalytic s) :
      newtonAnalyticAffineOp α a (newtonReflect f) = newtonReflect (newtonAnalyticAffineOp α a f) := by
    unfold NewtonStripReal at hr
    change newtonReflect f-a*newtonShiftAlg s α (newtonReflect f) =
      newtonReflect (f-a*newtonShiftAlg s α f)
    rw [newtonReflect_sub,newtonReflect_mul,newtonReflect_shift,hr]
  apply (newtonAnalyticAffineOp_bijective α a ha).1
  rw [newtonAnalyticAffineInverse_equation,hcomm,newtonAnalyticAffineInverse_equation]

def newtonReflectBlock {s : ℝ} (H : NewtonBlockIncrement s) : NewtonBlockIncrement s :=
  (newtonReflect H.1,newtonReflect H.2.1,newtonReflect H.2.2.1,newtonReflect H.2.2.2)

namespace NewtonSlowOperatorFrame

variable {s α : ℝ}

set_option maxHeartbeats 900000 in
theorem force_reflect (F : NewtonSlowOperatorFrame s α) (hN : NewtonNormalReal F.N)
    (H : NewtonBlockIncrement s) :
    F.force (newtonReflectBlock H) = newtonReflect (F.force H) := by
  have hp : newtonReflect F.P = F.P := F.slope_real hN
  let Q := newtonShiftAlg s α F.P
  have hq : newtonReflect Q = Q := by
    dsimp only [Q]
    rw [newtonReflect_shift,hp]
  change Q * newtonReflect H.2.2.2 - newtonReflect H.2.1 - F.P * newtonReflect H.1 +
    (Q*F.P)*newtonReflect H.2.2.1 =
    newtonReflect (Q * H.2.2.2 - H.2.1 - F.P * H.1 + (Q*F.P)*H.2.2.1)
  rw [newtonReflect_add]
  simp only [newtonReflect_sub,newtonReflect_mul,hq,hp]

theorem slopeResponse_reflect (F : NewtonSlowOperatorFrame s α) (hN : NewtonNormalReal F.N)
    (H : NewtonBlockIncrement s) :
    F.slopeResponse (newtonReflectBlock H) = newtonReflect (F.slopeResponse H) := by
  have hi : NewtonStripReal F.invFast := newtonReciprocal_real (F.fastQuotient_real hN) _ _
  have hc : NewtonStripReal (F.invFast*F.nSlow) :=
    newtonStripReal_mul hi (F.multiplier_real hN)
  change newtonAnalyticAffineInverse α _ F.coefBound (F.invFast * F.force (newtonReflectBlock H)) =
    newtonReflect (newtonAnalyticAffineInverse α _ F.coefBound (F.invFast*F.force H))
  rw [← newtonReflect_affineInverse F.coefBound hc,newtonReflect_mul,F.force_reflect hN,
    show newtonReflect F.invFast = F.invFast from hi]

set_option maxHeartbeats 900000 in
/-- The actual linear log response on the four normal-block entries
commutes with conjugation, including the solved variation of the slow line. -/
theorem logBlockResponse_reflect (F : NewtonSlowOperatorFrame s α) (hN : NewtonNormalReal F.N)
    (H : NewtonBlockIncrement s) :
    F.logBlockResponse (newtonReflectBlock H) = newtonReflect (F.logBlockResponse H) := by
  have hi : newtonReflect F.invSlow = F.invSlow := newtonReciprocal_real (F.multiplier_real hN) _ _
  have hp : newtonReflect F.P = F.P := F.slope_real hN
  have hc : newtonReflect F.N.c = F.N.c := hN.c
  change F.invSlow * (newtonReflect H.2.2.2 + F.P * newtonReflect H.2.2.1 +
      F.N.c * F.slopeResponse (newtonReflectBlock H)) =
    newtonReflect (F.invSlow * (H.2.2.2 + F.P * H.2.2.1 + F.N.c * F.slopeResponse H))
  simp only [newtonReflect_mul,newtonReflect_add,hi,hp,hc,F.slopeResponse_reflect hN]

#print axioms slope_real
#print axioms multiplier_real
#print axioms slopeResponse_reflect
#print axioms logBlockResponse_reflect

end NewtonSlowOperatorFrame
end
end BasinCrisis
