import NT.DynamicalSystems.BasinCrisis.NewtonLiteralScaledLimit

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Lift the normalized slow quotient vector to the literal phase,
fast, and height coordinates, choosing phase component zero. -/
def newtonScaledSlowLift {t α : ℝ} (F : NewtonSlowOperatorFrame t α)
    (u : NewtonAnalytic t) (z : fourierStrip t) : NewtonFrameVec :=
  (0,Complex.exp (u.val z)*F.P.val z,Complex.exp (u.val z))

/-- The two columns entering the strip solver are the two literal
ambient derivatives read in the frame at the shifted point. -/
theorem newton_sampled_normal_exact {s t α L : ℝ} (I : NewtonAdmissiblePath s) (ht : t < s)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I ht α).tangent.1.val z‖)
    (hL : 3 ≤ L) (hn : NearStripNormal t ((newtonSampledColumns I ht α).normal hy).stripValues L)
    (z : fourierStrip t) :
    let X := newtonSampledColumns I ht α
    let F := X.solveSlowFrame α hy hL hn
    let T := newtonVectorEval X.tangent z
    let D := I.ambient.first (newtonLiftPath I.k I.μ I.ν z)
    let B := newtonBaseFrame T (X.tangent_nonzero hy z)
    let A := B.symm (D ambientFastDirection)
    let C := B.symm (D ambientSlowDirection)
    (F.N.lam.val z = A.2.1) ∧ (F.N.b.val z = C.2.1) ∧
      (F.N.c.val z = A.2.2) ∧ (F.N.a.val z = C.2.2) := by
  let X := newtonSampledColumns I ht α
  let R := X.reciprocal hy
  have he : R.val z = (X.tangent.1.val z)⁻¹ := newtonAnalyticReciprocal_apply _ _ _ _
  have fa := newtonBaseReadAnalytic_eval R X.tangent X.fast z (X.tangent_nonzero hy z) he
  have sl := newtonBaseReadAnalytic_eval R X.tangent X.slow z (X.tangent_nonzero hy z) he
  have hF : newtonVectorEval X.fast z =
      I.ambient.first (newtonLiftPath I.k I.μ I.ν z) ambientFastDirection :=
    I.sampleFirst_eval ht.le ambientFastDirection z
  have hS : newtonVectorEval X.slow z =
      I.ambient.first (newtonLiftPath I.k I.μ I.ν z) ambientSlowDirection :=
    I.sampleFirst_eval ht.le ambientSlowDirection z
  rw [hF] at fa
  rw [hS] at sl
  exact ⟨congrArg (fun a : NewtonFrameVec => a.2.1) fa,
    congrArg (fun a : NewtonFrameVec => a.2.1) sl,
    congrArg (fun a : NewtonFrameVec => a.2.2) fa,
    congrArg (fun a : NewtonFrameVec => a.2.2) sl⟩

/-- Exact ambient derivative transport of the normalized vector.
The only error in the chosen zero-phase representative is a scalar
multiple of the actual tangent of the embedding at the target. -/
theorem newton_sampled_scaled_slow_transport {s t α L : ℝ} (I : NewtonAdmissiblePath s) (ht : t < s)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I ht α).tangent.1.val z‖)
    (hL : 3 ≤ L) (hn : NearStripNormal t ((newtonSampledColumns I ht α).normal hy).stripValues L)
    (u : NewtonAnalytic t)
    (hzero : newtonSampleScaleDefect ((newtonSampledColumns I ht α).solveSlowFrame α hy hL hn) u = 0)
    (z : fourierStrip t) :
    let X := newtonSampledColumns I ht α
    let F := X.solveSlowFrame α hy hL hn
    let D := I.ambient.first (newtonLiftPath I.k I.μ I.ν z)
    let v := newtonScaledSlowLift F u z
    let v' := newtonScaledSlowLift F u (stripTranslation t α z)
    ∃ b : ℂ, D (v,0,0) = v' + b • newtonVectorEval X.tangent z := by
  let X := newtonSampledColumns I ht α
  let F := X.solveSlowFrame α hy hL hn
  let D := I.ambient.first (newtonLiftPath I.k I.μ I.ν z)
  let T := newtonVectorEval X.tangent z
  let B := newtonBaseFrame T (X.tangent_nonzero hy z)
  let A := B.symm (D ambientFastDirection)
  let C := B.symm (D ambientSlowDirection)
  let v := newtonScaledSlowLift F u z
  let v' := newtonScaledSlowLift F u (stripTranslation t α z)
  let q := v.2.1 • A + v.2.2 • C
  have hq : B.symm (D (v,0,0)) = q := by
    have hv : (v,(0:ℂ),(0:ℂ)) = v.2.1 • ambientFastDirection + v.2.2 • ambientSlowDirection := by
      simp [v,newtonScaledSlowLift,ambientFastDirection,ambientSlowDirection,newtonFastUnit,newtonSlowUnit,
        Prod.smul_mk,Prod.mk_add_mk]
    rw [hv,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  have hscaled := scaled_slow_vector_of_zero F u hzero z
  obtain ⟨ha,hb,hc,hd⟩ := newton_sampled_normal_exact I ht hy hL hn z
  change F.N.lam.val z = A.2.1 at ha
  change F.N.b.val z = C.2.1 at hb
  change F.N.c.val z = A.2.2 at hc
  change F.N.a.val z = C.2.2 at hd
  dsimp only at hscaled
  rw [ha,hb,hc,hd] at hscaled
  have h₁ := congrArg Prod.fst hscaled
  have h₂ := congrArg Prod.snd hscaled
  have hqfast : q.2.1 = v'.2.1 := by
    change Complex.exp (u.val z)*F.P.val z*A.2.1 + Complex.exp (u.val z)*C.2.1 = _
    exact (by
      change Complex.exp (u.val z)*(A.2.1*F.P.val z+C.2.1) = _ at h₁
      convert h₁ using 1; ring)
  have hqslow : q.2.2 = v'.2.2 := by
    change Complex.exp (u.val z)*F.P.val z*A.2.2 + Complex.exp (u.val z)*C.2.2 = _
    exact (by
      change Complex.exp (u.val z)*(C.2.2+A.2.2*F.P.val z) = _ at h₂
      convert h₂ using 1; ring)
  refine ⟨q.1,?_⟩
  change D (v,0,0) = v' + q.1 • T
  rw [← B.apply_symm_apply (D (v,0,0)),hq]
  change (q.1*T.1,q.1*T.2.1+q.2.1,q.1*T.2.2+q.2.2) = _
  rw [hqfast,hqslow]
  apply Prod.ext
  · change q.1*T.1 = 0+q.1*T.1
    ring
  · apply Prod.ext
    · change q.1*T.2.1+v'.2.1 = v'.2.1+q.1*T.2.1
      ring
    · change q.1*T.2.2+v'.2.2 = v'.2.2+q.1*T.2.2
      ring

#print axioms newton_sampled_scaled_slow_transport

end
end CoupledNewtonData
end BasinCrisis
