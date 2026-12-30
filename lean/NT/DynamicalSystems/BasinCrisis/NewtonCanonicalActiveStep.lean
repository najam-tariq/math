import NT.DynamicalSystems.BasinCrisis.NewtonActiveNeighborhood

namespace BasinCrisis

noncomputable section

private theorem smallFrame_phase_le (u : NewtonFrameVec) : ‖u.1‖ ≤ ‖u‖ :=
  le_max_left _ _
private theorem smallFrame_fast_le (u : NewtonFrameVec) : ‖u.2.1‖ ≤ ‖u‖ :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem smallFrame_slow_le (u : NewtonFrameVec) : ‖u.2.2‖ ≤ ‖u‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- A uniform forward bound for the physical frame in the actual
small neighborhood. This includes the old scale and the tilted slow
column, as used by the embedding update. -/
theorem newtonCoupledFrame_forward_small {t : NewtonFrameVec} (ht : t.1 ≠ 0)
    {P h : ℂ} (htan : ‖t-newtonTangentUnit‖ ≤ 1/16)
    (hP : ‖P‖ ≤ 1/16) (hh : ‖h‖ ≤ 1/16) (v : NewtonFrameVec) :
    ‖newtonCoupledFrame t ht P h v‖ ≤ 2*‖v‖ := by
  have ht₀ : ‖t.1‖ ≤ 17/16 := by
    have hd : ‖t.1-1‖ ≤ 1/16 := (smallFrame_phase_le (t-newtonTangentUnit)).trans htan
    have hm := norm_sub_norm_le t.1 (1:ℂ)
    rw [norm_one] at hm
    linarith
  have ht₁ : ‖t.2.1‖ ≤ 1/16 := by
    simpa only [newtonTangentUnit,Prod.snd_sub,Prod.fst_sub,sub_zero] using
      (smallFrame_fast_le (t-newtonTangentUnit)).trans htan
  have ht₂ : ‖t.2.2‖ ≤ 1/16 := by
    simpa only [newtonTangentUnit,Prod.snd_sub,sub_zero] using
      (smallFrame_slow_le (t-newtonTangentUnit)).trans htan
  have he : ‖Complex.exp h‖ ≤ 9/8 := by
    have hb := (Complex.norm_exp_sub_one_le (hh.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    have htri := norm_sub_norm_le (Complex.exp h) (1:ℂ)
    rw [norm_one] at htri
    linarith
  have hup {u a : ℂ} {b : ℝ} (hu : ‖u‖ ≤ ‖v‖) (ha : ‖a‖ ≤ b) : ‖u*a‖ ≤ b*‖v‖ := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hs : ‖Complex.exp h*v.2.2‖ ≤ (9/8)*‖v‖ := by
    rw [mul_comm]
    exact hup (smallFrame_slow_le v) he
  have hp : ‖P*(Complex.exp h*v.2.2)‖ ≤ (1/16)*((9/8)*‖v‖) := by
    rw [norm_mul]
    exact mul_le_mul hP hs (norm_nonneg _) (by norm_num)
  apply norm_newtonFrameVec_le
  · change ‖v.1*t.1‖ ≤ _
    exact (hup (smallFrame_phase_le v) ht₀).trans (by linarith [norm_nonneg v])
  · change ‖v.1*t.2.1+(v.2.1+P*(Complex.exp h*v.2.2))‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add (hup (smallFrame_phase_le v) ht₁)
      ((norm_add_le _ _).trans (add_le_add (smallFrame_fast_le v) hp)))).trans
      (by linarith [norm_nonneg v])
  · change ‖v.1*t.2.2+Complex.exp h*v.2.2‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add (hup (smallFrame_phase_le v) ht₂) hs)).trans
      (by linarith [norm_nonneg v])

namespace CoupledNewtonData.NewtonOldState

variable {R s α T t L δ ε ρ K E : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem literal_correctionVector_budget (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E)
    (z : fourierStrip T) :
    ‖((newtonVectorEval (X.correctionVector hT p) z,p.2.2.2.1,p.2.2.2.2):NewtonParameterizedState)‖ ≤ K^49*E := by
  let w := stripInclusion hT z
  let t₀ := newtonVectorEval (newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k)) z
  let P := (newtonRestrict hT X.slowFrame.P).val z
  let u := (newtonRestrict hT X.scaleLog).val z
  have htEq : X.samples.tangent (stripTranslation s (-α) w) = t₀ :=
    X.tangent_unshift_eval w
  have ht : t₀.1 ≠ 0 := by
    rw [← htEq]
    exact X.samples.tangent_ne _
  have ht₁ : ‖t₀-newtonTangentUnit‖ ≤ 1/16 := by
    rw [← htEq]
    exact ((X.literal_frame_near A hlog).tangent _).trans A.radius_small
  have hP : ‖P‖ ≤ 1/16 := ((X.slowFrame.P.val.norm_coe_le_norm w).trans
    (X.literal_slope_small A)).trans A.radius_small
  have hu : ‖u‖ ≤ 1/16 := ((X.scaleLog.val.norm_coe_le_norm w).trans hlog).trans A.radius_small
  rw [X.correctionVector_frame hT p z ht]
  exact newton_joint_increment_bound hK hE p hp z (newtonCoupledFrame t₀ ht P u)
    (by norm_num) hK (newtonCoupledFrame_forward_small ht ht₁ hP hu)

/-- The solved canonical correction supplies the step bound on the
next active width, including a separately controlled tangent and both
physical parameters. -/
theorem literal_active_step_displacement (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (ht : t < T) (hK : 2 ≤ K) (hE : 0 ≤ E) (hGap : 1/((T-t)/2) ≤ K)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E)
    (η : NewtonAnalytic t) (hη : ‖η.val‖ ≤ K^48*E) :
    dist (newtonActiveSample (lt_of_lt_of_le ht (hT.trans h.le)) I.k
      (newtonRestrict (ht.le.trans hT) X.scaleLog) I.μ I.ν)
      (newtonActiveSample ht (X.correctedDisplacement hT p)
        (X.correctedScaleLog (ht.le.trans hT) η) (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2)) ≤ K^50*E := by
  have hDir := (newtonDirectionSize_le _ _).1 hp
  exact newtonActiveSample_correction (hT.trans h.le) ht hK hE hGap I.k
    (X.correctionVector hT p) (newtonRestrict (ht.le.trans hT) X.scaleLog) η I.μ I.ν p.2.2.2.1 p.2.2.2.2
    (fun z => (le_max_left _ _).trans (X.literal_correctionVector_budget A hlog hT hK hE p hp z))
    hη hDir.2.2.2.1 hDir.2.2.2.2

#print axioms literal_correctionVector_budget
#print axioms literal_active_step_displacement

end CoupledNewtonData.NewtonOldState

#print axioms newtonCoupledFrame_forward_small

end
end BasinCrisis
