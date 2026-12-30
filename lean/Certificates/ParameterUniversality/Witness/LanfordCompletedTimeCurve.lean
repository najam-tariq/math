import Witness.LanfordSignedCurveJetChart

namespace FeigenbaumTangency
open Set Function Filter Asymptotics
open scoped Topology
noncomputable section

private theorem timeJetDirection_quadEstimate {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H)
    (hEven : ∀ t, Function.Even (fun x => H (t,x))) (hZero : ∀ t, H (t,0)=0) (m : ℕ) :
    ∃ M≥0, ∀ t : ℝ, |t|≤1 →
      let w := timeJetDirection H hH hEven hZero
      ‖oldRealJetDense m (w 0 t) -
        (oldRealJetDense m (w 0 0)+t • oldRealJetDense m (w 1 0)+(t^2/2) • oldRealJetDense m (w 2 0))‖
        ≤ M*|t|^3 := by
  obtain ⟨M,hM,hR⟩ := uniform_slice_quadratic_remainder hH m
  let w := timeJetDirection H hH hEven hZero
  refine ⟨M,hM,fun t ht => ?_⟩
  let r := w 0 t-(w 0 0+t • w 1 0+(t^2/2) • w 2 0)
  have hr : ‖oldRealJetDense m r‖≤M*|t|^3 := by
    apply (oldRealFullJet_norm_iff m r.val r.property.1 (mul_nonneg hM (pow_nonneg (abs_nonneg t) 3))).2
    have he : r.val = fun x => H (t,x)-(H (0,x)+
        t*deriv (fun s => H (s,x)) 0+(t^2/2)*iteratedDeriv 2 (fun s => H (s,x)) 0) := by
      funext x
      change H (t,x)-(H (0,x)+t*iteratedDeriv 1 (fun s => H (s,x)) 0+
        (t^2/2)*iteratedDeriv 2 (fun s => H (s,x)) 0)=_
      rw [iteratedDeriv_one]
    rw [he]
    exact hR t ht
  simpa only [r,map_sub,map_add,map_smul] using hr

set_option maxHeartbeats 500000 in
/-- Differentiation of the completed curve in its ambient product is justified
by the uniform remainder in the same sup norm, not just by evaluation. -/
theorem completed_timeCurve_hasDerivAt {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H)
    (hEven : ∀ t, Function.Even (fun x => H (t,x))) (hZero : ∀ t, H (t,0)=0) (m : ℕ) (t : ℝ) :
    let w := timeJetDirection H hH hEven hZero
    HasDerivAt (fun s => (oldRealJetDense m (w 0 s) : OldRealFullJets m))
      (oldRealJetDense m (w 1 t) : OldRealFullJets m) t := by
  let w := timeJetDirection H hH hEven hZero
  let X := fun i s => (oldRealJetDense m (w i s) : OldRealFullJets m)
  let J : ℝ×ℝ→ℝ := fun z => H (t+z.1,z.2)
  have hJ : ContDiff ℝ shapeSmoothOrder J :=
    hH.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hJe (s : ℝ) : Function.Even (fun x => J (s,x)) := hEven (t+s)
  have hJz (s : ℝ) : J (s,0)=0 := hZero (t+s)
  let v := timeJetDirection J hJ hJe hJz
  have hShift (i : ℕ) (s : ℝ) : v i s=w i (t+s) := by
    apply Subtype.ext
    funext x
    exact congrFun (iteratedDeriv_comp_const_add i (fun q => H (q,x)) t) s
  obtain ⟨M,hM,hR⟩ := timeJetDirection_quadEstimate hJ hJe hJz m
  have hr (s : ℝ) (hs : |s|≤1) :
      ‖X 0 (t+s)-(X 0 t+s • X 1 t+(s^2/2) • X 2 t)‖≤ M*|s|^3 := by
    have h := hR s hs
    dsimp only at h
    change ‖oldRealJetDense m (v 0 s)-(oldRealJetDense m (v 0 0)+s • oldRealJetDense m (v 1 0)+
      (s^2/2) • oldRealJetDense m (v 2 0))‖≤_ at h
    simp only [hShift,add_zero] at h
    exact h
  change HasDerivAt (X 0) (X 1 t) t
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  have hl : (fun s : ℝ => (M+‖X 2 t‖/2)*s^2) =o[𝓝 (0:ℝ)] fun s => s :=
    (isLittleO_pow_id (𝕜:=ℝ) (n:=2) (by decide)).const_mul_left _
  filter_upwards [hl.bound hε,Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with s he hs
  have hs' : |s|≤1 := (show |s|<1 by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hs).le
  have hEq : X 0 (t+s)-X 0 t-s • X 1 t =
      (X 0 (t+s)-(X 0 t+s • X 1 t+(s^2/2) • X 2 t))+(s^2/2) • X 2 t := by abel
  change ‖X 0 (t+s)-X 0 t-s • X 1 t‖≤ε*‖s‖
  rw [hEq]
  refine (norm_add_le _ _).trans ((add_le_add (hr s hs') le_rfl).trans ?_)
  have hs23 : |s|^3 ≤ |s|^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hs'
  have hb := mul_le_mul_of_nonneg_left hs23 hM
  have hE : ‖(M+‖X 2 t‖/2)*s^2‖ = (M+‖X 2 t‖/2)*|s|^2 := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (by positivity)]
  rw [hE] at he
  refine le_trans ?_ he
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add hb le_rfl).trans_eq (by ring)

/-- All time derivatives commute with the passage to completed old jets. -/
theorem completed_timeJet_hasDerivAt {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H)
    (hEven : ∀ t, Function.Even (fun x => H (t,x))) (hZero : ∀ t, H (t,0)=0)
    (m i : ℕ) (t : ℝ) :
    let w := timeJetDirection H hH hEven hZero
    HasDerivAt (fun s => (oldRealJetDense m (w i s):OldRealFullJets m))
      (oldRealJetDense m (w (i+1) t):OldRealFullJets m) t := by
  let J : ℝ×ℝ→ℝ := fun z => iteratedDeriv i (fun s => H (s,z.2)) z.1
  have hJs : ContDiff ℝ shapeSmoothOrder J := by
    change ContDiff ℝ shapeSmoothOrder (fun z : ℝ×ℝ => iteratedDeriv i (fun s => H (s,z.2)) z.1)
    simp_rw [timeSlice_iteratedDeriv_eq_planePartial hH i]
    exact iter_planePartial_smooth hH timeDirection i
  have hJe (s : ℝ) : Function.Even (fun x => J (s,x)) := by
    intro x
    change iteratedDeriv i (fun q => H (q,-x)) s=iteratedDeriv i (fun q => H (q,x)) s
    rw [show (fun q => H (q,-x)) = fun q => H (q,x) from funext (fun q => hEven q x)]
  have hJz (s : ℝ) : J (s,0)=0 := by simp [J,hZero]
  let w := timeJetDirection H hH hEven hZero
  let v := timeJetDirection J hJs hJe hJz
  have hVal (s : ℝ) : v 0 s=w i s := rfl
  have hDer : v 1 t=w (i+1) t := by
    apply Subtype.ext
    funext x
    change iteratedDeriv 1 (fun s => iteratedDeriv i (fun q => H (q,x)) s) t =
      iteratedDeriv (i+1) (fun q => H (q,x)) t
    rw [iteratedDeriv_one,iteratedDeriv_succ]
  have h := completed_timeCurve_hasDerivAt hJs hJe hJz m t
  change HasDerivAt (fun s => (oldRealJetDense m (v 0 s):OldRealFullJets m))
    (oldRealJetDense m (v 1 t):OldRealFullJets m) t at h
  simpa only [hVal,hDer] using h

/-- The lifted curve is smooth in the completed jet norm. -/
theorem completed_timeJet_smooth {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H)
    (hEven : ∀ t, Function.Even (fun x => H (t,x))) (hZero : ∀ t, H (t,0)=0)
    (m i : ℕ) :
    ContDiff ℝ shapeSmoothOrder
      (fun s => (oldRealJetDense m (timeJetDirection H hH hEven hZero i s):OldRealFullJets m)) := by
  let w := timeJetDirection H hH hEven hZero
  let X := fun i t => (oldRealJetDense m (w i t):OldRealFullJets m)
  have hD (j : ℕ) (t : ℝ) : HasDerivAt (X j) (X (j+1) t) t :=
    completed_timeJet_hasDerivAt hH hEven hZero m j t
  have hDr (j : ℕ) : Differentiable ℝ (X j) := fun t => (hD j t).differentiableAt
  have hDer (j : ℕ) : deriv (X j)=X (j+1) := funext fun t => (hD j t).deriv
  change ContDiff ℝ shapeSmoothOrder (X i)
  apply contDiff_infty.2
  intro r
  induction r generalizing i with
  | zero => exact contDiff_zero.2 (hDr i).continuous
  | succ r ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,hDer]
    refine ⟨hDr i,fun h => ?_,ih (i+1)⟩
    exact False.elim (WithTop.coe_ne_top h)

/-- The actual normalized signed family admits a smooth time curve in the
completed real old-jet space, with the checked second derivative and uniform
cubic remainder at the fixed point. -/
theorem LanfordBranchSetup.signed_family_completed_time_curve
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (D : AnalyticQuadraticConjugateData F v b Φ)
    (m : ℕ) :
    let G := oddQuadraticConjugate F v Φ
    ∃ (Z : ℝ → CompletedOldRealJets m) (h : oldSmoothEvenDirections) (M : ℝ),
      ContDiff ℝ shapeSmoothOrder (fun t => (Z t : OldRealFullJets m)) ∧
      Z 0=0 ∧ deriv (fun t => (Z t : OldRealFullJets m)) 0=0 ∧
      deriv (deriv (fun t => (Z t : OldRealFullJets m))) 0=oldRealJetDense m h ∧ 0≤M ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ f : oldSmoothEvenDirections, Z t=oldRealJetDense m f ∧
        EqOn f.val (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1)) ∧
      EqOn h.val (normalizedMapTangent F (familySecondTimeJet G)) (Icc (-1) 1) ∧
      ∀ t : ℝ, |t|≤1 → ‖Z t-(t^2/2) • oldRealJetDense m h‖≤M*|t|^3 := by
  obtain ⟨H,hH,hEven,hZero,M,hM,h0,h1,hEq,h2,hRem⟩ :=
    B.signed_family_uniform_quadratic_jet D m
  let w := timeJetDirection H hH hEven hZero
  let X := fun i t => (oldRealJetDense m (w i t):OldRealFullJets m)
  have hd (j : ℕ) : deriv (X j)=X (j+1) := funext fun t =>
    (completed_timeJet_hasDerivAt hH hEven hZero m j t).deriv
  refine ⟨fun t => oldRealJetDense m (w 0 t),w 2 0,M,
    completed_timeJet_smooth hH hEven hZero m 0,h0,?_,?_,hM,?_,h2,hRem⟩
  · change deriv (X 0) 0=0
    rw [hd]
    exact congrArg Subtype.val h1
  · change deriv (deriv (X 0)) 0=_
    rw [hd,hd]
  · exact hEq.mono fun t ht => ⟨w 0 t,rfl,ht⟩

#print axioms completed_timeCurve_hasDerivAt
#print axioms completed_timeJet_hasDerivAt
#print axioms LanfordBranchSetup.signed_family_completed_time_curve
end
end FeigenbaumTangency
