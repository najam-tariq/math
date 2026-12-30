import Witness.LanfordLeftBumpTest
import Witness.LanfordSmoothConjugateJets

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Infinitesimal postconjugacy of a map by a coordinate field. -/
def oddInfinitesimalConjugacy (F w : ℝ→ℝ) (x : ℝ) : ℝ :=
  w (F x)-deriv F x*w x

/-- Field in the rescaled coordinate, corrected to vanish at one. -/
def normalizedRescaledField (w : ℝ→ℝ) (r x : ℝ) : ℝ :=
  (w (r*x)-x*w r)/r

private theorem rescaledField_comp (w : ℝ→ℝ) {r s : ℝ} (hr : r≠0) (hs : s≠0) :
    normalizedRescaledField (normalizedRescaledField w r) s =
      normalizedRescaledField w (r*s) := by
  funext x
  unfold normalizedRescaledField
  rw [← mul_assoc]
  field_simp
  ring

private theorem normalized_rescaled_one (w : ℝ→ℝ) {r : ℝ} :
    normalizedRescaledField w r 1=0 := by simp [normalizedRescaledField]

private theorem normalized_rescaled_odd {w : ℝ→ℝ} (hw : IsOddField w) (r : ℝ) :
    IsOddField (normalizedRescaledField w r) := by
  intro x
  unfold normalizedRescaledField
  rw [mul_neg,hw,neg_mul,←neg_div]
  ring

private theorem normalized_rescaled_smooth {w : ℝ→ℝ} (hw : ContDiff ℝ shapeSmoothOrder w)
    (r : ℝ) : ContDiff ℝ shapeSmoothOrder (normalizedRescaledField w r) :=
  ((hw.comp (contDiff_const.mul contDiff_id)).sub (contDiff_id.mul contDiff_const)).div_const _

private theorem real_fixed_derivative_product {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) {s : ℝ} (hs : s≠0)
    (hFix : ∀ x∈Icc (-1:ℝ) 1, F (F (s*x))=s*F x) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    deriv F (F (s*x))*deriv F (s*x)=deriv F x := by
  have hd := hF.differentiable (by simp [shapeSmoothOrder])
  have hlin : HasDerivAt (fun y : ℝ => s*y) s x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul s
  have hIn : HasDerivAt (fun y => F (s*y)) (deriv F (s*x)*s) x :=
    (hd (s*x)).hasDerivAt.comp x hlin
  have hRaw : HasDerivAt (fun y => F (F (s*y)))
      (deriv F (F (s*x))*(deriv F (s*x)*s)) x :=
    (hd (F (s*x))).hasDerivAt.comp x hIn
  have hFixed := ((hd x).hasDerivAt.const_mul s).hasDerivWithinAt.congr_of_mem hFix hx
  have hU := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x hx
  have he := (hRaw.hasDerivWithinAt.derivWithin hU).symm.trans (hFixed.derivWithin hU)
  apply mul_right_cancel₀ hs
  calc
    _ = deriv F (F (s*x))*(deriv F (s*x)*s) := mul_assoc _ _ _
    _ = s*deriv F x := he
    _ = _ := mul_comm _ _

/-- The exact commutation relation for the real tangent and infinitesimal
conjugation, with rescaling and the endpoint normalization both included. -/
theorem normalized_tangent_conjugacy_rescales {F w : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hs : F 1≠0) (hw : w 1=0)
    (hFix : ∀ x∈Icc (-1:ℝ) 1, F (F (F 1*x))=F 1*F x) :
    EqOn (normalizedRealReturnTangent F (oddInfinitesimalConjugacy F w))
      (oddInfinitesimalConjugacy F (normalizedRescaledField w (F 1))) (Icc (-1) 1) := by
  intro x hx
  have hDiff := real_fixed_derivative_product hF hs hFix hx
  have hReturn : normalizedRealReturn F x=F x := by
    unfold normalizedRealReturn
    rw [hFix x hx,mul_comm]
    exact mul_div_cancel_right₀ _ hs
  rw [normalizedRealReturnTangent_apply]
  dsimp only
  unfold oddInfinitesimalConjugacy
  rw [hw,mul_zero,sub_zero,hFix x hx,hReturn,←hDiff]
  unfold normalizedRescaledField
  field_simp
  ring

/-- Recenter an odd infinitesimal coordinate change to fix the tip value. -/
def endpointNormalizedOdd (v : ℝ→ℝ) (x : ℝ) : ℝ := v x-v 1*x

theorem normalizedMapTangent_oddInfinitesimalConjugacy {F v : ℝ→ℝ}
    (h0 : F 0=1) (hv : IsOddField v) :
    normalizedMapTangent F (oddInfinitesimalConjugacy F v) =
      oddInfinitesimalConjugacy F (endpointNormalizedOdd v) := by
  have hv0 : v 0=0 := by have h := hv 0; rw [neg_zero] at h; linarith
  funext x
  change oddInfinitesimalConjugacy F v x+
    oddInfinitesimalConjugacy F v 0*(x*deriv F x-F x)=_
  unfold oddInfinitesimalConjugacy endpointNormalizedOdd
  rw [h0,hv0,mul_zero,sub_zero]
  ring

def LanfordBranchSetup.oddConjugacyDirection {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    {w : ℝ→ℝ} (hw : ContDiff ℝ shapeSmoothOrder w) (ho : IsOddField w) (h1 : w 1=0) :
    oldSmoothEvenDirections := by
  have hf := B.branch.smoothF
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  refine ⟨oddInfinitesimalConjugacy F w,(hw.comp hf).sub (hd.mul hw),?_,?_⟩
  · intro x
    unfold oddInfinitesimalConjugacy
    rw [B.chart.evenF,even_derivative_odd B.chart.evenF,ho,neg_mul_neg]
  · have h0 : w 0=0 := by have h := ho 0; rw [neg_zero] at h; linarith
    unfold oddInfinitesimalConjugacy
    rw [B.branch.critical_value,h1,h0,mul_zero,sub_zero]

/-- The fields from repeated normalization tend to zero in every finite jet.
At scale zero the two divided differences are evaluated by continuity. -/
private theorem rescaled_conjugacy_finite_jet_small {F w : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder F) (hw : ContDiff ℝ shapeSmoothOrder w) (h0 : w 0=0)
    {s : ℝ} (hs : s≠0) (hs' : |s|<1) (m : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,
      FiniteJetBound m (oddInfinitesimalConjugacy F (normalizedRescaledField w (s^n)))
        (Icc (-1:ℝ) 1) ε := by
  let v : ℝ×ℝ → ℝ := fun z => z.2*(smoothZeroSlope w (z.1*z.2)-smoothZeroSlope w z.1)
  have hv : ContDiff ℝ shapeSmoothOrder v := contDiff_snd.mul
    (((smoothZeroSlope_smooth hw).comp (contDiff_fst.mul contDiff_snd)).sub
      ((smoothZeroSlope_smooth hw).comp contDiff_fst))
  let H : ℝ×ℝ → ℝ := fun z => v (z.1,F z.2)-deriv F z.2*v z
  have hH : ContDiff ℝ shapeSmoothOrder H :=
    (hv.comp (contDiff_fst.prodMk (hf.comp contDiff_snd))).sub
      ((((contDiff_infty_iff_deriv.mp hf).2).comp contDiff_snd).mul hv)
  have hZero : ∀ x, H (0,x)=0 := by intro x; simp [H,v]
  have hvEq {r : ℝ} (hr : r≠0) (x : ℝ) : v (r,x)=normalizedRescaledField w r x := by
    have hA := smoothZeroSlope_mul_arg hw h0 (r*x)
    have hB := smoothZeroSlope_mul_arg hw h0 r
    change x*(smoothZeroSlope w (r*x)-smoothZeroSlope w r)=(w (r*x)-x*w r)/r
    apply (eq_div_iff hr).2
    linear_combination hA-x*hB
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_abs_lt_one hs').eventually
    (smooth_slice_finiteJet_tendsto hH m hε)] with n hn
  have he : (fun x => H (s^n,x)-H (0,x)) =
      oddInfinitesimalConjugacy F (normalizedRescaledField w (s^n)) := by
    funext x
    rw [hZero,sub_zero]
    change v (s^n,F x)-deriv F x*v (s^n,x)=_
    rw [hvEq (pow_ne_zero n hs),hvEq (pow_ne_zero n hs)]
    rfl
  rwa [he] at hn

/-- The bounded spectral left functional annihilates every smooth odd
coordinate change after endpoint normalization. Repeated scaling makes its
jets tend to zero, whereas the eigenfunctional would expand a nonzero value. -/
theorem LanfordBranchSetup.left_normal_vanishes_on_odd_conjugacy
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) {lam : ℝ} (hLam : 1<lam)
    (hLeft : ∀ z, L (B.realJetLinearReturn 4 z)=lam*L z)
    {w : ℝ→ℝ} (hw : ContDiff ℝ shapeSmoothOrder w) (ho : IsOddField w) (h1 : w 1=0) :
    L (oldRealJetDense 4 (B.oddConjugacyDirection hw ho h1))=0 := by
  let A := B.realJetLinearReturn 4
  let z := oldRealJetDense 4 (B.oddConjugacyDirection hw ho h1)
  let s := F 1
  have hs : s≠0 := B.real_scale_ne_zero
  have hs' : |s|<1 := by dsimp [s]; rw [B.branch.right_endpoint,abs_neg,abs_of_pos B.branch.scale_pos]
                         exact B.branch.scale_lt_one
  have h0 : w 0=0 := by have h := ho 0; rw [neg_zero] at h; linarith
  let wN := fun n : ℕ => normalizedRescaledField w (s^n)
  let dN := fun n : ℕ => B.oddConjugacyDirection
    (normalized_rescaled_smooth hw (s^n)) (normalized_rescaled_odd ho (s^n))
    (normalized_rescaled_one w (r:=s^n))
  have hEq₀ : wN 0=w := by funext x; simp [wN,normalizedRescaledField,h1]
  have hEq (n : ℕ) : normalizedRescaledField (wN n) s=wN (n+1) := by
    change normalizedRescaledField (normalizedRescaledField w (s^n)) s =
      normalizedRescaledField w (s^(n+1))
    rw [rescaledField_comp _ (pow_ne_zero n hs) hs,pow_succ]
  have hFx x (hx : x∈Icc (-1:ℝ) 1) : F (F (F 1*x))=F 1*F x := by
    rw [B.branch.right_endpoint]; exact hFixed x hx
  have hIter (n : ℕ) : (A^[n]) z=oldRealJetDense 4 (dN n) := by
    induction n with
    | zero =>
      change oldRealJetDense 4 _=oldRealJetDense 4 _
      apply oldRealJetDense_eq_of_eqOn
      intro x _
      change oddInfinitesimalConjugacy F w x=oddInfinitesimalConjugacy F (wN 0) x
      rw [hEq₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change B.realJetLinearReturn 4 (oldRealJetDense 4 (dN n))=_
      rw [B.realJetLinearReturn_dense]
      apply oldRealJetDense_eq_of_eqOn
      have hRes := normalized_tangent_conjugacy_rescales B.branch.smoothF hs
        (normalized_rescaled_one w (r:=s^n)) hFx
      change EqOn (normalizedRealReturnTangent F (oddInfinitesimalConjugacy F (wN n)))
        (oddInfinitesimalConjugacy F (wN (n+1))) _
      rw [← hEq n]
      exact hRes
  have hT : Tendsto (fun n => (A^[n]) z) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [rescaled_conjugacy_finite_jet_small B.branch.smoothF hw h0 hs hs' 4
      (half_pos hε)] with n hn
    change dist (((A^[n]) z).val : OldRealFullJets 4) 0 < ε
    rw [dist_zero_right,hIter]
    exact ((oldRealFullJet_norm_iff 4 (dN n).val (dN n).property.1 (half_pos hε).le).2 hn).trans_lt
      (half_lt_self hε)
  have hLT : Tendsto (fun n => L ((A^[n]) z)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,map_zero] using (L.continuous.tendsto 0).comp hT
  have hSmall : ∀ᶠ n in atTop, |L ((A^[n]) z)| < 1 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
      hLT.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
  have hEig (n : ℕ) : L ((A^[n]) z)=lam^n*L z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',hLeft,ih,pow_succ',mul_assoc]
  change L z=0
  by_contra hne
  have hGrow : Tendsto (fun n : ℕ => lam^n*|L z|) atTop atTop :=
    Tendsto.atTop_mul_const (abs_pos.mpr hne) (tendsto_pow_atTop_atTop_of_one_lt hLam)
  have hBad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hSmall,hGrow.eventually_gt_atTop 1] with n hsmall hlarge
    rw [hEig n,abs_mul,abs_of_nonneg (pow_nonneg (by linarith only [hLam]) _)] at hsmall
    exact hsmall.not_gt hlarge
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBad
  exact hN N le_rfl

#print axioms normalized_tangent_conjugacy_rescales
#print axioms normalizedMapTangent_oddInfinitesimalConjugacy
#print axioms LanfordBranchSetup.left_normal_vanishes_on_odd_conjugacy
end
end FeigenbaumTangency
