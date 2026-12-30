import NT.DynamicalSystems.BasinCrisis.FixedDisplacementPersistence

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal BasinCrisis

noncomputable section

/-- Literal triangular linearization of the quarter-sheet
reference fixed point, with one expanding direction and two
strictly contracting center multipliers. -/
structure QuarterSaddleData (k : ℕ) (δ ν ε η μ : ℝ) where
  p : LiftState
  height_interior : p.2.2∈Ioo 0 highTop
  base_quarter : p.1=1/4
  shift_eq : referenceRealLift k δ ν ε η μ p=p+deckTranslation (k:ℤ) 0
  angleFactor : ℝ
  heightFactor : ℝ
  angle_stable : angleFactor∈Ioo 0 1
  height_stable : heightFactor∈Ioo 0 1
  horizontal_derivative : ∀ v : LiftState,
    (fderiv ℝ (referenceRealLift k δ ν ε η μ) p v).1=(4*(k:ℝ)+1)*v.1
  center_derivative : ∀ v : CenterVector,
    fderiv ℝ (referenceRealLift k δ ν ε η μ) p (0,v)=(0,(angleFactor*v.1,heightFactor*v.2))

set_option maxHeartbeats 1200000 in
noncomputable def reference_quarter_saddle_at {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8)
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (k : ℕ) {rep z : ℝ}
    (hCos : 0<cos (2*π*rep)) (hFix : referenceAngleLift δ ν (1/4) rep=rep)
    (hz : z∈Ioo (0:ℝ) highTop) (hzFix : realHeight ε η μ quarter z=z) :
    QuarterSaddleData k δ ν ε η μ := by
  let θ := (1/2:ℝ)-rep
  let p : LiftState := (1/4,θ,z)
  have hShift : referenceRealLift k δ ν ε η μ p=p+deckTranslation (k:ℤ) 0 := by
    have ht : 2*π*θ=π-2*π*rep := by dsimp [θ]; ring
    have hθ : sin (2*π*θ)=sin (2*π*rep) := by rw [ht,sin_pi_sub]
    have hQ : sin (2*π*(1/4))=1 := by rw [show 2*π*(1/4)=π/2 by ring,sin_pi_div_two]
    have hQ' : sin (4*π*(1/4))=0 := by rw [show 4*π*(1/4)=π by ring,sin_pi]
    have hEq : ν+(δ/(2*π))*sin (2*π*rep)=0 := by
      unfold referenceAngleLift at hFix
      rw [hQ,hQ',one_mul,zero_mul,add_zero] at hFix
      linarith only [hFix]
    apply Prod.ext
    · change (4*(k:ℝ)+1)*(1/4)=1/4+(((k:ℤ):ℝ))
      push_cast
      ring
    · apply Prod.ext
      · have hRhs : (p+deckTranslation (k:ℤ) 0).2.1=θ := by
          change θ+((0:ℤ):ℝ)=θ
          simp
        rw [hRhs]
        change referenceAngleLift δ ν (1/4) θ=θ
        unfold referenceAngleLift
        rw [hQ,hQ',one_mul,zero_mul,add_zero,hθ]
        linarith only [hEq]
      · change z-ε*radial z+ε*(η*(1-cos (2*π*(1/4)))-μ)=z+0
        unfold realHeight forcing at hzFix
        rw [cos1_quarter] at hzFix
        rw [show 2*π*(1/4)=π/2 by ring,cos_pi_div_two,add_zero]
        exact hzFix
  let a := 1+δ*cos (2*π*θ)
  let h := 1-ε*deriv radial z
  have hcosNeg : cos (2*π*θ)<0 := by
    rw [show 2*π*θ=π-2*π*rep by dsimp [θ]; ring,cos_pi_sub]
    exact neg_neg_of_pos hCos
  have ha : a∈Ioo (0:ℝ) 1 := by
    have hh := mul_le_mul_of_nonneg_left (neg_one_le_cos (2*π*θ)) hδ.le
    have ht := mul_neg_of_pos_of_neg hδ hcosNeg
    dsimp [a]
    exact ⟨by linarith only [hh,hδ'],by linarith only [ht]⟩
  have hh : h∈Ioo (0:ℝ) 1 := by
    have hz' : z∈Icc (-2:ℝ) 2 := ⟨by linarith only [hz.1],hz.2.le.trans (by norm_num)⟩
    have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB₀ z hz')) P.positive_step.le
    have hPos := mul_pos P.positive_step (hz.1.trans_le (radial_deriv_lower_on_upper (Ioo_subset_Icc_self hz)))
    dsimp [h]
    exact ⟨by linarith only [hb,hεB],by linarith only [hPos]⟩
  refine ⟨p,hz,rfl,hShift,a,h,ha,hh,?_,?_⟩
  · intro v
    rw [referenceRealLift_fderiv]
    rfl
  · intro v
    rw [reference_center_derivative]
    change (0,(physicalAngularMultiplier δ (quarter,(θ:Circle),z)*v.1,
      (1-ε*deriv radial z)*v.2))=(0,(a*v.1,h*v.2))
    simp only [physicalAngularMultiplier,sin1_quarter,sin2_quarter,one_mul,mul_one,mul_zero,
      sub_zero,cos1_coe_all,a,h]

theorem reference_quarter_saddle_at_point {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8)
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (k : ℕ) {rep z : ℝ}
    (hCos : 0<cos (2*π*rep)) (hFix : referenceAngleLift δ ν (1/4) rep=rep)
    (hz : z∈Ioo (0:ℝ) highTop) (hzFix : realHeight ε η μ quarter z=z) :
    (reference_quarter_saddle_at P hδ hδ' hεB hB₀ k hCos hFix hz hzFix).p=(1/4,1/2-rep,z) :=
  rfl

set_option maxHeartbeats 1200000 in
theorem reference_quarter_saddle_data {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ ≤ 1/8) (hν : 0<ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B₀)
    (hμ : μ ≤ 0) (hμρ : |μ| ≤ ρ) (k : ℕ) :
    Nonempty (QuarterSaddleData k δ ν ε η μ) := by
  obtain ⟨rep,hRep,hSin,hCos,hFix,_⟩ := quarter_repelling_phase hδ hν hν'
  obtain ⟨z,hz,hzFix,_⟩ := referenceQuarter_height_attracts P hεB hB₀ hμ hμρ
  exact ⟨reference_quarter_saddle_at P hδ hδ' hεB hB₀ k hCos hFix hz hzFix⟩

namespace QuarterSaddleData

variable {k : ℕ} {δ ν ε η μ : ℝ} (D : QuarterSaddleData k δ ν ε η μ)

theorem unstable_eigenvector (hk : 0 < k) :
    ∃ u : CenterVector, fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p (1,u)=
      (4*(k:ℝ)+1) • ((1:ℝ),u) := by
  let d := fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p
  let m := 4*(k:ℝ)+1
  have hm : 1 < m := by
    have h : 0 < (k:ℝ) := by exact_mod_cast hk
    dsimp [m]
    linarith only [h]
  let c := (d (1,0)).2
  let u : CenterVector := (c.1/(m-D.angleFactor),c.2/(m-D.heightFactor))
  refine ⟨u,?_⟩
  have h : d (1,u)=d (1,0)+d (0,u) := by rw [←d.map_add]; simp
  apply Prod.ext
  · change (d (1,u)).1=m*1
    exact D.horizontal_derivative _
  · change (d (1,u)).2=m • u
    rw [h]
    have hD : d (0,u)=(0,(D.angleFactor*u.1,D.heightFactor*u.2)) := D.center_derivative _
    rw [hD]
    apply Prod.ext
    · have hpos : 0 < m-D.angleFactor := sub_pos.mpr (D.angle_stable.2.trans hm)
      change c.1+D.angleFactor*(c.1/(m-D.angleFactor))=m*(c.1/(m-D.angleFactor))
      field_simp [hpos.ne']; ring
    · have hpos : 0 < m-D.heightFactor := sub_pos.mpr (D.height_stable.2.trans hm)
      change c.2+D.heightFactor*(c.2/(m-D.heightFactor))=m*(c.2/(m-D.heightFactor))
      field_simp [hpos.ne']; ring

theorem center_contracts (v : CenterVector) :
    ‖fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p (0,v)‖ ≤
      (max D.angleFactor D.heightFactor)*‖v‖ := by
  rw [D.center_derivative]
  have h : ‖((0:ℝ),(D.angleFactor*v.1,D.heightFactor*v.2))‖=
      ‖(D.angleFactor*v.1,D.heightFactor*v.2)‖ := by
    rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
  rw [h,Prod.norm_mk,max_le_iff,norm_mul,norm_mul,
    Real.norm_of_nonneg D.angle_stable.1.le,Real.norm_of_nonneg D.height_stable.1.le]
  exact ⟨mul_le_mul (le_max_left _ _) (norm_fst_le _) (norm_nonneg _)
      (D.angle_stable.1.le.trans (le_max_left _ _)),
    mul_le_mul (le_max_right _ _) (norm_snd_le _) (norm_nonneg _)
      (D.height_stable.1.le.trans (le_max_right _ _))⟩

theorem displacement_linear_equiv (hk : 0 < k) :
    ∃ J : LiftState ≃L[ℝ] LiftState, (J : LiftOperator)=
      fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p-ContinuousLinearMap.id ℝ LiftState := by
  let d := fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p
  let T := d-ContinuousLinearMap.id ℝ LiftState
  have hK (v : LiftState) (hv : T v=0) : v=0 := by
    have hEq : d v=v := sub_eq_zero.mp hv
    have hF := congrArg Prod.fst hEq
    change (d v).1=v.1 at hF
    rw [D.horizontal_derivative] at hF
    have hm : 0<(k:ℝ) := by exact_mod_cast hk
    have h₁ : v.1=0 := by
      have h := mul_eq_zero.mp (show (4*(k:ℝ))*v.1=0 by linarith only [hF])
      exact h.resolve_left (by positivity)
    have hV : v=(0,v.2) := Prod.ext h₁ rfl
    rw [hV] at hEq
    change fderiv ℝ (referenceRealLift k δ ν ε η μ) D.p (0,v.2)=(0,v.2) at hEq
    rw [D.center_derivative] at hEq
    have ha := congrArg (fun w : LiftState => w.2.1) hEq
    have hb := congrArg (fun w : LiftState => w.2.2) hEq
    change D.angleFactor*v.2.1=v.2.1 at ha
    change D.heightFactor*v.2.2=v.2.2 at hb
    have ha' : v.2.1=0 := (mul_eq_zero.mp (show (D.angleFactor-1)*v.2.1=0 by linarith only [ha])).resolve_left
      (sub_neg.mpr D.angle_stable.2).ne
    have hb' : v.2.2=0 := (mul_eq_zero.mp (show (D.heightFactor-1)*v.2.2=0 by linarith only [hb])).resolve_left
      (sub_neg.mpr D.height_stable.2).ne
    exact Prod.ext h₁ (Prod.ext ha' hb')
  have hInj : Injective T := fun a b hab =>
    sub_eq_zero.mp (hK (a-b) (by rw [T.map_sub,hab,sub_self]))
  exact ⟨(LinearEquiv.ofInjectiveEndo T.toLinearMap hInj).toContinuousLinearEquiv,rfl⟩

end QuarterSaddleData

set_option maxHeartbeats 900000 in
/-- Continue the chosen reference saddle, retaining its
actual lift displacement. -/
theorem QuarterSaddleData.fixed_point_near
    {k : ℕ} {δ ν ε η μ : ℝ} (D : QuarterSaddleData k δ ν ε η μ) (hk : 0 < k) :
    ∀ a>0, ∃ s r : ℝ, 0 < s ∧ s<a ∧ 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
        Semiconj liftProjection L F →
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ q∈Metric.closedBall D.p s,
          q.2.2∈Ioo 0 highTop ∧ L q=q+deckTranslation (k:ℤ) 0 ∧
          F (liftProjection q)=liftProjection q ∧
          ∀ y∈Metric.closedBall D.p s, L y=y+deckTranslation (k:ℤ) 0 → y=q := by
  obtain ⟨J,hJ⟩ := D.displacement_linear_equiv hk
  intro a ha
  let b := min a (min D.p.2.2 (highTop-D.p.2.2))
  have hb : 0<b := lt_min ha (lt_min D.height_interior.1 (sub_pos.mpr D.height_interior.2))
  have hR := (referenceRealLift_contDiff k δ ν ε η μ).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  obtain ⟨s,r,hs,hsb,hr,hMain⟩ := fixed_displacement_persists hR D.shift_eq J hJ hb
  have hBand (q : LiftState) (hq : q∈Metric.closedBall D.p s) : q.2.2∈Ioo 0 highTop := by
    have hDist : ‖q-D.p‖ ≤ s := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hq
    have hH : |q.2.2-D.p.2.2| ≤ s := (norm_snd_le (q-D.p).2).trans ((norm_snd_le (q-D.p)).trans hDist)
    have hs₁ : s<D.p.2.2 := hsb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs₂ : s<highTop-D.p.2.2 := hsb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith only [(abs_le.mp hH).1,hs₁],by linarith only [(abs_le.mp hH).2,hs₂]⟩
  refine ⟨s,r,hs,hsb.trans_le (min_le_left _ _),hr,fun L F hL hSemi hNear => ?_⟩
  obtain ⟨q,hq,hLq,hUniq⟩ := hMain L (hL.differentiable (by norm_num))
    (fun x hx => hNear.map_error x (Ioo_subset_Icc_self (hBand x hx)))
    (fun x hx => hNear.first_error x (Ioo_subset_Icc_self (hBand x hx)))
  refine ⟨q,hq,hBand q hq,hLq,?_,hUniq⟩
  rw [←hSemi.eq q,hLq]
  have hzero : ((k:ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨(k:ℤ),by simp [zsmul_eq_mul]⟩
  simp [liftProjection,deckTranslation,hzero]

set_option maxHeartbeats 900000 in
/-- The quarter-sheet fixed point continues for actual nearby
lifts. It retains its exact deck displacement and remains an
interior fixed point after physical projection. -/
theorem nearby_quarter_fixed_point
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ ≤ 1/8) (hν : 0<ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B₀)
    (hμ : μ ≤ 0) (hμρ : |μ| ≤ ρ) {k : ℕ} (hk : 0 < k) :
    ∃ D : QuarterSaddleData k δ ν ε η μ, ∀ a>0, ∃ s r : ℝ, 0 < s ∧ s<a ∧ 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
        Semiconj liftProjection L F →
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ q∈Metric.closedBall D.p s,
          q.2.2∈Ioo 0 highTop ∧ L q=q+deckTranslation (k:ℤ) 0 ∧
          F (liftProjection q)=liftProjection q ∧
          ∀ y∈Metric.closedBall D.p s, L y=y+deckTranslation (k:ℤ) 0 → y=q := by
  obtain ⟨D⟩ := reference_quarter_saddle_data P hδ hδ' hν hν' hεB hB₀ hμ hμρ k
  exact ⟨D,D.fixed_point_near hk⟩

#print axioms reference_quarter_saddle_at_point
#print axioms reference_quarter_saddle_data
#print axioms QuarterSaddleData.unstable_eigenvector
#print axioms QuarterSaddleData.center_contracts
#print axioms QuarterSaddleData.displacement_linear_equiv
#print axioms QuarterSaddleData.fixed_point_near
#print axioms nearby_quarter_fixed_point

end
end BasinCrisis
