import NT.DynamicalSystems.BasinCrisis.NewtonLiteralSeedState
import NT.DynamicalSystems.BasinCrisis.NewtonConstructedConjugacy
import Mathlib.Analysis.Complex.RealDeriv
import NT.DynamicalSystems.BasinCrisis.NewtonSlowRotationBounds
import NT.DynamicalSystems.BasinCrisis.NewtonSampledRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonHessianOperatorBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Two old states of the same path sample the same normal block
after restriction. Uniqueness then identifies their scale defects
when the log scales agree under that restriction. -/
theorem NewtonOldState.scale_defect_restrict_width {R s t α : ℝ}
    {I : NewtonAdmissiblePath R} {hs : s < R} {ht : t < R}
    (X : NewtonOldState I hs α) (Y : NewtonOldState I ht α)
    (hst : s ≤ t) (hu : X.scaleLog = newtonRestrict hst Y.scaleLog) :
    newtonSampleScaleDefect X.slowFrame X.scaleLog =
      newtonRestrict hst (newtonSampleScaleDefect Y.slowFrame Y.scaleLog) := by
  have hr : X.raw = Y.raw.restrict hst := newtonSampledColumns_restrict_width I ht hst α
  have hn : X.slowFrame.N = (Y.slowFrame.restrict hst).N := by
    change X.raw.normal X.tangentLower = newtonNormalRestrict hst (Y.raw.normal Y.tangentLower)
    rw [← Y.raw.normal_restrict hst Y.tangentLower]
    congr 1
  rw [newtonSampleScaleDefect_restrict,hu]
  exact newtonSampleScaleDefect_congr_frame hn _

/-- A near-diagonal seed block has a small actual slow graph, with
its size proportional to the normal-jet error. -/
theorem slow_seed_slope_bound {s α σ : ℝ}
    (F : NewtonSlowOperatorFrame s α) (hσ : 0 ≤ σ)
    (hJet : ∀ z, ‖F.N.lam.val z-(F.L:ℂ)‖ ≤ σ ∧ ‖F.N.b.val z‖ ≤ σ ∧
      ‖F.N.c.val z‖ ≤ σ ∧ ‖F.N.a.val z-1‖ ≤ σ) :
    ‖F.P.val‖ ≤ 2*σ := by
  let J : NormalBlock (StripFunction s) := ⟨BoundedContinuousFunction.const _ (F.L:ℂ),0,0,1⟩
  have hJ : NearStripNormal s J F.L := by
    intro z
    constructor <;> norm_num [stripNormalAt,J]
  have hEq : SlowGraphEquation α J 0 := by
    intro z
    change 0 = (1*0-0)/((F.L:ℂ)-0*0)
    simp
  have h₁ : ‖F.N.lam.val-J.lam‖ ≤ σ :=
    (BoundedContinuousFunction.norm_le hσ).2 fun z => (hJet z).1
  have h₂ : ‖F.N.b.val-J.b‖ ≤ σ := by
    change ‖F.N.b.val-0‖ ≤ σ
    rw [sub_zero]
    exact (BoundedContinuousFunction.norm_le hσ).2 fun z => (hJet z).2.1
  have h₃ : ‖F.N.c.val-J.c‖ ≤ σ := by
    change ‖F.N.c.val-0‖ ≤ σ
    rw [sub_zero]
    exact (BoundedContinuousFunction.norm_le hσ).2 fun z => (hJet z).2.2.1
  have h₄ : ‖F.N.a.val-J.a‖ ≤ σ :=
    (BoundedContinuousFunction.norm_le hσ).2 fun z => (hJet z).2.2.2
  simpa only [sub_zero] using slow_graph_block_stability F.large F.near hJ hσ
    h₁ h₂ h₃ h₄ F.small (by simp) F.graph hEq

set_option maxHeartbeats 1100000 in
/-- Comparing the zero-log-scale seed on a wider strip gives a
small mixed scale residual on the original active strip. The
actual slope of the older seed is used in the angle-shift term. -/
theorem literal_seed_scale_from_wide_frames {R S s t α β D σ : ℝ}
    {I : NewtonAdmissiblePath R} {J : NewtonAdmissiblePath S}
    {hs : s < R} {hs' : s < S} {ht : t < R} {ht' : t < S}
    (X : NewtonOldState I hs α) (Y : NewtonOldState J hs' β)
    (F : NewtonOldState I ht α) (G : NewtonOldState J ht' β)
    (hst : s < t) (hX : X.scaleLog = 0) (hY : Y.scaleLog = 0) (hL : G.L = F.L)
    (hσ : 0 ≤ σ)
    (hJet : ∀ z, ‖G.slowFrame.N.lam.val z-(G.slowFrame.L:ℂ)‖ ≤ σ ∧
      ‖G.slowFrame.N.b.val z‖ ≤ σ ∧ ‖G.slowFrame.N.c.val z‖ ≤ σ ∧
      ‖G.slowFrame.N.a.val z-1‖ ≤ σ)
    (hΔ : NewtonNormalDifferenceBound F.slowFrame.N G.slowFrame.N (D*|α-β|)) :
    ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog-newtonSampleScaleDefect Y.slowFrame Y.scaleLog).val‖ ≤
      (3*D+σ/((t-s)/2)/2)*|α-β| := by
  let r := newtonRestrict hst.le
  have hX' := newtonSampleScaleDefect_congr_frame
    (show X.slowFrame.N = (F.slowFrame.restrict hst.le).N from by
      have hr : X.raw = F.raw.restrict hst.le := newtonSampledColumns_restrict_width I ht hst.le α
      change X.raw.normal X.tangentLower = newtonNormalRestrict hst.le (F.raw.normal F.tangentLower)
      rw [← F.raw.normal_restrict hst.le F.tangentLower]
      congr 1) (0:NewtonAnalytic s)
  have hY' := newtonSampleScaleDefect_congr_frame
    (show Y.slowFrame.N = (G.slowFrame.restrict hst.le).N from by
      have hr : Y.raw = G.raw.restrict hst.le := newtonSampledColumns_restrict_width J ht' hst.le β
      change Y.raw.normal Y.tangentLower = newtonNormalRestrict hst.le (G.raw.normal G.tangentLower)
      rw [← G.raw.normal_restrict hst.le G.tangentLower]
      congr 1) (0:NewtonAnalytic s)
  have hgap := (half_pos (sub_pos.mpr hst)).le
  have hP := slow_seed_slope_bound G.slowFrame hσ hJet
  have h := slow_scale_residual_rotation_variation hst F.slowFrame G.slowFrame hL hΔ 0 0
  have hP' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP hgap) (abs_nonneg (α-β))
  rw [hX,hY,hX',hY',← map_zero r,← newtonSampleScaleDefect_restrict,← newtonSampleScaleDefect_restrict,← map_sub r]
  have he : ‖((0:NewtonAnalytic t)-(0:NewtonAnalytic t)).val‖ = 0 := by simp
  have hv : ‖(0:NewtonAnalytic t).val‖=0 := by simp
  simp only [he,hv,zero_div,zero_mul,add_zero] at h
  refine h.trans ?_
  nlinarith [show (2*σ/((t-s)/2))*|α-β|=2*(σ/((t-s)/2)*|α-β|) by ring]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 950000 in
/-- Compare the ambient first jets along the real seed parameter
segment using just the Hessian in the angular direction. -/
theorem newton_seed_first_jet_angle_bound (A : NewtonDeckAmbient)
    {a b α β D : ℝ} (hα : α ∈ Set.Icc a b) (hβ : β ∈ Set.Icc a b)
    (z : ℂ) (hTube : ∀ t ∈ Set.Icc a b, newtonSeedInput t z ∈ A.tube)
    (hJet : ∀ t ∈ Set.Icc a b, ‖A.second (newtonSeedInput t z) ((0,0,1):NewtonParameterizedState)‖ ≤ D) :
    ‖A.first (newtonSeedInput α z)-A.first (newtonSeedInput β z)‖ ≤ D*|α-β| := by
  let Q : NewtonParameterizedState := (newtonReferenceCircle z,0,0)
  let F := fun t : ℂ => A.first (Q+t • ((0,0,1):NewtonParameterizedState))
  have he (t : ℝ) : Q+(t:ℂ) • ((0,0,1):NewtonParameterizedState) = newtonSeedInput t z := by
    simp [Q,newtonSeedInput,Prod.smul_mk,Prod.mk_add_mk]
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivWithinAt (fun u : ℝ => A.first (newtonSeedInput u z))
        (A.second (newtonSeedInput t z) ((0,0,1):NewtonParameterizedState)) (Set.Icc a b) t := by
    have hQ : HasDerivAt (fun u : ℂ => Q+u • ((0,0,1):NewtonParameterizedState)) ((0,0,1):NewtonParameterizedState) (t:ℂ) := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (t:ℂ)).smul_const ((0,0,1):NewtonParameterizedState)).const_add Q)
    have ha : HasFDerivAt A.first (A.second (Q+(t:ℂ) • ((0,0,1):NewtonParameterizedState)))
        (Q+(t:ℂ) • ((0,0,1):NewtonParameterizedState)) :=
      (A.first_analytic _ ((he t).symm ▸ hTube t ht)).differentiableAt.hasFDerivAt
    have hb : HasDerivAt F (A.second (Q+(t:ℂ) • ((0,0,1):NewtonParameterizedState)) ((0,0,1):NewtonParameterizedState)) (t:ℂ) :=
      ha.comp_hasDerivAt (t:ℂ) hQ
    rw [he] at hb
    have he' : (fun t : ℝ => F (t:ℂ)) = fun t : ℝ => A.first (newtonSeedInput t z) := by
      funext u
      exact congrArg A.first (he u)
    have hr := hb.complexToReal_fderiv'.comp t (Complex.ofRealCLM.hasFDerivAt (x:=t))
    have hr' : HasDerivAt (fun t : ℝ => F (t:ℂ))
        (A.second (newtonSeedInput t z) ((0,0,1):NewtonParameterizedState)) t := by simpa using hr.hasDerivAt
    rw [he'] at hr'
    exact hr'.hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hJet hβ hα

/-- The seed normal coordinates are the actual fast and slow
entries of the two sampled ambient columns. -/
theorem literal_seed_normal_read {R s a α r C : ℝ}
    (A : NewtonDeckAmbient) (jets : NewtonUniformSeedJets A a α r C) (hRa : R ≤ a) (h : s < R)
    (F : NewtonOldState (newtonLiteralSeedPath A jets hRa) h α) (z : fourierStrip s) :
    stripNormalAt F.slowFrame.N.stripValues z =
      newtonNormalBlock (newtonStatePartial (A.first (newtonSeedInput α z))).toLinearMap
        newtonTangentUnit newtonSeedTangentNonzero := by
  have hSeed : newtonActiveSample h (newtonLiteralSeedPath A jets hRa).k 0
      (newtonLiteralSeedPath A jets hRa).μ (newtonLiteralSeedPath A jets hRa).ν = newtonActiveSeed s α :=
    newtonActiveSample_seed h α
  have ht : F.samples.tangent z = newtonTangentUnit := by
    exact congrArg (fun q : NewtonLimitState s => q.2.1 (stripTranslation s α z)) hSeed
  have hD : F.samples.derivative z =
      (newtonStatePartial (A.first (newtonSeedInput α z))).toLinearMap := by
    change (newtonStatePartial (A.first (newtonLiftPath (0:NewtonAnalyticVector R) 0 (α:ℂ) z))).toLinearMap = _
    rw [newtonLiftPath,newtonLiftEmbedding_zero]
    rfl
  rw [F.normal_eval,hD]
  generalize (newtonStatePartial (A.first (newtonSeedInput α z))).toLinearMap = D
  have hEq (v : NewtonFrameVec) (hv : v.1 ≠ 0) (he : v = newtonTangentUnit) :
      newtonNormalBlock D v hv = newtonNormalBlock D newtonTangentUnit newtonSeedTangentNonzero := by
    subst v
    rfl
  exact hEq _ _ ht

theorem normal_seed_read_difference {s α β M : ℝ}
    {F : NewtonSlowOperatorFrame s α} {G : NewtonSlowOperatorFrame s β}
    (A B : fourierStrip s → NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (hM : 0 ≤ M) (hΔ : ∀ z, ‖A z-B z‖ ≤ M)
    (hF : ∀ z, stripNormalAt F.N.stripValues z =
      newtonNormalBlock (newtonStatePartial (A z)).toLinearMap newtonTangentUnit newtonSeedTangentNonzero)
    (hG : ∀ z, stripNormalAt G.N.stripValues z =
      newtonNormalBlock (newtonStatePartial (B z)).toLinearMap newtonTangentUnit newtonSeedTangentNonzero) :
    NewtonNormalDifferenceBound F.N G.N M := by
  have col (z : fourierStrip s) (v : NewtonParameterizedState) (hv : ‖v‖ = 1) :
      ‖A z v-B z v‖ ≤ M := by
    have he := (A z-B z).le_opNorm v
    rw [hv,mul_one] at he
    exact he.trans (hΔ z)
  have hfast (z : fourierStrip s) := col z ambientFastDirection (newtonAmbientBasis_norm (1:Fin 5))
  have hslow (z : fourierStrip s) := col z ambientSlowDirection (newtonAmbientBasis_norm (2:Fin 5))
  constructor <;> apply (BoundedContinuousFunction.norm_le hM).2 <;> intro z
  · have hm := congrArg NormalBlock.lam (hF z)
    have hn := congrArg NormalBlock.lam (hG z)
    change ‖(stripNormalAt F.N.stripValues z).lam-(stripNormalAt G.N.stripValues z).lam‖ ≤ _
    rw [hm,hn]
    unfold newtonNormalBlock
    simp only [newtonSeedTangentFrame_inverse]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hfast z)
  · have hm := congrArg NormalBlock.b (hF z)
    have hn := congrArg NormalBlock.b (hG z)
    change ‖(stripNormalAt F.N.stripValues z).b-(stripNormalAt G.N.stripValues z).b‖ ≤ _
    rw [hm,hn]
    unfold newtonNormalBlock
    simp only [newtonSeedTangentFrame_inverse]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hslow z)
  · have hm := congrArg NormalBlock.c (hF z)
    have hn := congrArg NormalBlock.c (hG z)
    change ‖(stripNormalAt F.N.stripValues z).c-(stripNormalAt G.N.stripValues z).c‖ ≤ _
    rw [hm,hn]
    unfold newtonNormalBlock
    simp only [newtonSeedTangentFrame_inverse]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hfast z)
  · have hm := congrArg NormalBlock.a (hF z)
    have hn := congrArg NormalBlock.a (hG z)
    change ‖(stripNormalAt F.N.stripValues z).a-(stripNormalAt G.N.stripValues z).a‖ ≤ _
    rw [hm,hn]
    unfold newtonNormalBlock
    simp only [newtonSeedTangentFrame_inverse]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hslow z)

/-- The initial mixed logarithmic bound for two literal seed paths.
The wide normal-block comparison is obtained from the directional
Hessian bound along the real seed segment, not from unrelated
first-jet errors on the two endpoints. -/
theorem literal_seed_scale_angular_from_jet_tests
    {R S a a' s t α β L δ ε r r' C C' σ D lo hi : ℝ}
    (A : NewtonDeckAmbient)
    (jets : NewtonUniformSeedJets A a α r C) (jets' : NewtonUniformSeedJets A a' β r' C')
    (hRa : R ≤ a) (hSa : S ≤ a')
    {hs : s < R} {hs' : s < S} {ht : t < R} {ht' : t < S}
    (X : NewtonOldState (newtonLiteralSeedPath A jets hRa) hs α)
    (Y : NewtonOldState (newtonLiteralSeedPath A jets' hSa) hs' β)
    (F : NewtonOldState (newtonLiteralSeedPath A jets hRa) ht α)
    (G : NewtonOldState (newtonLiteralSeedPath A jets' hSa) ht' β)
    (hst : s < t) (hX : X.scaleLog = 0) (hY : Y.scaleLog = 0) (hL : G.L = F.L) (hL' : G.L = L)
    (hα : α ∈ Set.Icc lo hi) (hβ : β ∈ Set.Icc lo hi) (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (hGJet : ∀ z : fourierStrip t, ‖A.first (newtonSeedInput β z)-complexReferenceAxisJet L δ ε z 0‖ ≤ σ)
    (hTube : ∀ z : fourierStrip t, ∀ u ∈ Set.Icc lo hi, newtonSeedInput u z ∈ A.tube)
    (hDer : ∀ z : fourierStrip t, ∀ u ∈ Set.Icc lo hi,
      ‖A.second (newtonSeedInput u z) ((0,0,1):NewtonParameterizedState)‖ ≤ D) :
    ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog-newtonSampleScaleDefect Y.slowFrame Y.scaleLog).val‖ ≤
      (3*D+σ/((t-s)/2)/2)*|α-β| := by
  have hWide (z : fourierStrip t) := literal_seed_normal_read A jets hRa ht F z
  have hWide' (z : fourierStrip t) := literal_seed_normal_read A jets' hSa ht' G z
  have hΔ : NewtonNormalDifferenceBound F.slowFrame.N G.slowFrame.N (D*|α-β|) :=
    normal_seed_read_difference (fun z => A.first (newtonSeedInput α z)) (fun z => A.first (newtonSeedInput β z))
      (mul_nonneg hD (abs_nonneg _))
      (fun z => newton_seed_first_jet_angle_bound A hα hβ z (hTube z) (hDer z)) hWide hWide'
  refine literal_seed_scale_from_wide_frames X Y F G hst hX hY hL hσ ?_ hΔ
  intro z
  change ‖(stripNormalAt G.slowFrame.N.stripValues z).lam-(G.slowFrame.L:ℂ)‖ ≤ σ ∧
    ‖(stripNormalAt G.slowFrame.N.stripValues z).b‖ ≤ σ ∧
    ‖(stripNormalAt G.slowFrame.N.stripValues z).c‖ ≤ σ ∧
    ‖(stripNormalAt G.slowFrame.N.stripValues z).a-1‖ ≤ σ
  rw [hWide' z,show G.slowFrame.L = L from hL']
  exact newtonSeed_normal_block_close z _ (hGJet z)

/-- Construct the two wider reads from the literal seed tube data.
The comparison therefore applies to the original active seed
states without requiring a new choice of their active slow graphs. -/
theorem literal_seed_scale_from_tube_tests
    {R S a a' s t α β L δ ε r r' C C' σ σ₂ σ₂' ρ ρ' room room' D lo hi ref : ℝ}
    (A : NewtonDeckAmbient) (hA : NewtonAmbientReal A)
    (B : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ room)
    (B' : NewtonLiteralTubeData A a' β L δ ε r' C' σ σ₂' ρ' room')
    (hRa : R ≤ a) (hSa : S ≤ a') {hs : s < R} {hs' : s < S}
    (X : NewtonOldState (newtonLiteralSeedPath A B.jets hRa) hs α)
    (Y : NewtonOldState (newtonLiteralSeedPath A B'.jets hSa) hs' β)
    (hst : s < t) (ht : t < R) (ht' : t < S)
    (hX : X.scaleLog = 0) (hY : Y.scaleLog = 0) (hL : 3 ≤ L) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1/8)
    (hρ : σ ≤ ρ) (hρ' : σ ≤ ρ')
    (hValue : ∀ z ∈ fourierStrip R, ‖A.G (newtonSeedInput α z)-
      complexLiteralReference L δ ε ref (newtonSeedInput α z)‖ ≤ σ)
    (hValue' : ∀ z ∈ fourierStrip S, ‖A.G (newtonSeedInput β z)-
      complexLiteralReference L δ ε ref (newtonSeedInput β z)‖ ≤ σ)
    (hα : α ∈ Set.Icc lo hi) (hβ : β ∈ Set.Icc lo hi) (hD : 0 ≤ D)
    (hTube : ∀ z : fourierStrip t, ∀ u ∈ Set.Icc lo hi, newtonSeedInput u z ∈ A.tube)
    (hDer : ∀ z : fourierStrip t, ∀ u ∈ Set.Icc lo hi,
      ‖A.second (newtonSeedInput u z) ((0,0,1):NewtonParameterizedState)‖ ≤ D) :
    ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog-newtonSampleScaleDefect Y.slowFrame Y.scaleLog).val‖ ≤
      (3*D+σ/((t-s)/2)/2)*|α-β| := by
  obtain ⟨F,hFL,_⟩ := literal_seed_old_state A hA B hRa ht hL hσ hσ₁ hρ hValue
  obtain ⟨G,hGL,_⟩ := literal_seed_old_state A hA B' hSa ht' hL hσ hσ₁ hρ' hValue'
  exact literal_seed_scale_angular_from_jet_tests A B.jets B'.jets hRa hSa X Y F G hst hX hY
    (hGL.trans hFL.symm) hGL hα hβ hσ hD
    (fun z => B'.first z (lt_of_lt_of_le z.property (ht'.le.trans hSa))) hTube hDer

#print axioms NewtonOldState.scale_defect_restrict_width
#print axioms slow_seed_slope_bound
#print axioms literal_seed_scale_from_wide_frames
#print axioms newton_seed_first_jet_angle_bound
#print axioms literal_seed_normal_read
#print axioms normal_seed_read_difference
#print axioms literal_seed_scale_angular_from_jet_tests
#print axioms literal_seed_scale_from_tube_tests

end
end CoupledNewtonData
end BasinCrisis
