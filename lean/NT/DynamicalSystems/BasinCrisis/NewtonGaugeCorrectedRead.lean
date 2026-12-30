import NT.DynamicalSystems.BasinCrisis.NewtonGaugePhaseZeroScale
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function
open scoped Topology ComplexConjugate BoundedContinuousFunction
noncomputable section

/-- The outgoing phase of the transported slow vector divided by
its incoming exponential scale. -/
def gaugeSlowPhaseFactor (m δ : ℝ) (ν : ℂ) (k : ℂ→NewtonFrameVec) (P : ℂ→ℂ) (z : ℂ) : ℂ :=
  referenceGaugeSlope m δ ν (k z).1 *
    Complex.cos (gaugeCircleFrequency*(k z).2.1)*P z

private theorem slowPhaseFactor_differentiable {s t m δ : ℝ} (ht : t ≤ s)
    (ν : ℂ) (k : NewtonAnalyticVector s) (P : NewtonAnalytic t) :
    DifferentiableOn ℂ (gaugeSlowPhaseFactor m δ ν (newtonLiftEmbedding k) (stripExtend P.val))
      (fourierStrip t) := by
  have hSub : fourierStrip t ⊆ fourierStrip s := fun _ hz => hz.trans_le ht
  have hK := (newtonLiftEmbedding_differentiable k).mono hSub
  have hθ := (differentiableOn_const (c:=gaugeCircleFrequency)).mul hK.fst
  have hFast := (differentiableOn_const (c:=gaugeCircleFrequency)).mul hK.snd.fst
  have hSin := Complex.differentiable_sin.comp_differentiableOn hθ
  have hCos := Complex.differentiable_cos.comp_differentiableOn hθ
  unfold gaugeSlowPhaseFactor referenceGaugeSlope
  exact (((hSin.const_mul _).add (hCos.const_mul _)).const_mul _ |>.div_const _).mul
    (Complex.differentiable_cos.comp_differentiableOn hFast) |>.mul P.property.1

private theorem slowPhaseFactor_periodic {s t m δ : ℝ}
    (ν : ℂ) (k : NewtonAnalyticVector s) (P : NewtonAnalytic t) (z : ℂ) :
    gaugeSlowPhaseFactor m δ ν (newtonLiftEmbedding k) (stripExtend P.val) (z+1)=
      gaugeSlowPhaseFactor m δ ν (newtonLiftEmbedding k) (stripExtend P.val) z := by
  unfold gaugeSlowPhaseFactor
  rw [newtonLiftEmbedding_deck,stripExtend_periodic P.property.2]
  change referenceGaugeSlope _ _ _ ((newtonLiftEmbedding k z).1+1) *
    Complex.cos (gaugeCircleFrequency*((newtonLiftEmbedding k z).2.1+0))*_ =_
  rw [referenceGaugeSlope_deck,add_zero]

private theorem slowPhaseFactor_real {s t m δ : ℝ} {ν : ℂ} (hν : star ν=ν)
    {k : NewtonAnalyticVector s} (hk : NewtonVectorReal k)
    {P : NewtonAnalytic t} (hP : NewtonStripReal P) (z : ℂ) :
    gaugeSlowPhaseFactor m δ ν (newtonLiftEmbedding k) (stripExtend P.val) (conj z)=
      conj (gaugeSlowPhaseFactor m δ ν (newtonLiftEmbedding k) (stripExtend P.val) z) := by
  unfold gaugeSlowPhaseFactor
  rw [newtonLiftEmbedding_star hk, newtonStripReal_extend hP, map_mul,map_mul]
  let p := newtonLiftEmbedding k z
  change referenceGaugeSlope m δ ν (star p.1) *
      Complex.cos (gaugeCircleFrequency * star p.2.1) * conj (stripExtend P.val z) =
    conj (referenceGaugeSlope m δ ν p.1) * conj (Complex.cos (gaugeCircleFrequency*p.2.1)) *
      conj (stripExtend P.val z)
  have he := referenceGaugeSlope_star m δ ν p.1
  rw [hν] at he
  rw [he,←Complex.cos_conj,map_mul]
  have hω : conj gaugeCircleFrequency=gaugeCircleFrequency := by
    rw [gaugeCircleFrequency,map_mul,Complex.conj_ofReal, map_ofNat]
  rw [hω]
  rfl

private theorem tangent_close_on_strip {t α d : ℝ} {y : NewtonLimitState t}
    (Z : y.AnalyticRead) (hNear : dist y (newtonActiveSeed t α)≤d)
    (q : fourierStrip t) :
    ‖deriv (newtonLiftEmbedding Z.k) q-newtonTangentUnit‖≤d := by
  rw [(Z.tangent q).deriv]
  have h := (newtonActive_dist_components hNear).2.1
  exact (BoundedContinuousFunction.norm_coe_le_norm (y.2.1-(newtonActiveSeed t α).2.1) q).trans h

private theorem complex_ofReal_re_eq_of_star {z : ℂ} (h : star z=z) : (z.re:ℂ)=z := by
  have hi := Complex.conj_eq_iff_im.mp h
  exact Complex.ext rfl (by simp [hi])

set_option maxHeartbeats 1900000 in
/-- Correct the restored scale by the true outgoing tangent. The
input bound is on the bounded phase coefficient (before multiplication
by the slow scale), so the error is proportional to the restored
circle's tangent distance from the seed. -/
theorem restored_gauge_corrected_log_scale
    {m δ s t α d M : ℝ} (C : NewtonGaugeCoordinates m δ)
    {x : NewtonLimitState s} {y : NewtonLimitState t}
    (Y : x.AnalyticRead) (Z : y.AnalyticRead) (ht₀ : 0<t) (ht : t<s)
    (hY : x.Real) (hZ : y.Real)
    (hSource : ∀ z∈fourierStrip t, x.tracePath z∈C.source)
    (hTrace : ∀ z∈fourierStrip t, y.tracePath z=complexReferenceGauge m δ (x.tracePath z))
    (hNear : dist y (newtonActiveSeed t α)≤d) (hd : d≤1/2)
    {F : NewtonSlowOperatorFrame t α} (hF : NewtonStripReal F.P)
    {u : NewtonAnalytic t} (hu : NewtonStripReal u)
    (hM : 0≤M)
    (hFactor : ∀ z∈fourierStrip t,
      ‖gaugeSlowPhaseFactor m δ x.2.2.2.2 (newtonLiftEmbedding Y.k) (stripExtend F.P.val) z‖≤M)
    (hSmall : 2*M*d≤1/2) :
    let P := fun θ : ℝ => x.tracePath (θ:ℂ)
    let V := fun θ : ℝ => physicalDirectionOfNewton (gaugeDerivativeState (m:=m) (δ:=δ) (P θ)
      (newtonScaledSlowLift F u (stripRealPoint ht₀ θ)))
    let U := fun θ : ℝ => physicalDirectionOfNewton (gaugeDerivativeState (m:=m) (δ:=δ) (P θ)
      (newtonVectorEval (newtonLiftTangent ht Y.k) (stripRealPoint ht₀ θ)))
    (∀ θ, 0 < (U θ).1.1.1) ∧
    (∀ θ, ‖V θ‖ ≤ max M 1 * Real.exp ‖u.val‖) ∧
    ∃ u' : NewtonAnalytic t, NewtonStripReal u' ∧ ‖u'.val‖≤‖u.val‖+(3/2)*(2*M*d) ∧
      ∀ θ : ℝ, Real.exp (newtonRealAxis u' θ)=(physicalPhaseZero (V θ) (U θ)).1.1.2 := by
  dsimp only
  let Γ := gaugeSlowPhaseFactor m δ x.2.2.2.2 (newtonLiftEmbedding Y.k) (stripExtend F.P.val)
  let T := deriv (newtonLiftEmbedding Z.k)
  let f := fun q : ℂ => -(Γ q*(T q).2.2/(T q).1)
  let P := fun θ : ℝ => x.tracePath (θ:ℂ)
  let g := gaugeDerivativeState (m:=m) (δ:=δ)
  let z := stripRealPoint ht₀
  let v := fun θ => newtonScaledSlowLift F u (z θ)
  let V := fun θ => physicalDirectionOfNewton (g (P θ) (v θ))
  let U := fun θ => physicalDirectionOfNewton
    (g (P θ) (newtonVectorEval (newtonLiftTangent ht Y.k) (z θ)))
  have hd₀ : 0≤d := dist_nonneg.trans hNear
  have hD (q : ℂ) (hq : q∈fourierStrip t) : ‖T q-newtonTangentUnit‖≤d :=
    tangent_close_on_strip Z hNear ⟨q,hq⟩
  have h₁ (q : ℂ) (hq : q∈fourierStrip t) : ‖(T q).1-1‖≤d :=
    (norm_fst_le (T q-newtonTangentUnit)).trans (hD q hq)
  have h₂ (q : ℂ) (hq : q∈fourierStrip t) : ‖(T q).2.2‖≤d := by
    have hB := ((norm_snd_le (T q-newtonTangentUnit).2).trans
      (norm_snd_le (T q-newtonTangentUnit))).trans (hD q hq)
    change ‖(T q).2.2-0‖≤d at hB
    simpa only [sub_zero] using hB
  have hRe (q : ℂ) (hq : q∈fourierStrip t) : 1/2≤(T q).1.re := by
    have hh := (Complex.abs_re_le_norm ((T q).1-1)).trans (h₁ q hq)
    rw [Complex.sub_re,Complex.one_re] at hh
    linarith only [(abs_le.mp hh).1,hd]
  have hN (q : ℂ) (hq : q∈fourierStrip t) : 1/2≤‖(T q).1‖ :=
    (hRe q hq).trans (Complex.re_le_norm _)
  have hNZ (q : ℂ) (hq : q∈fourierStrip t) : (T q).1≠0 := by
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hN q hq))
  have hTP (q : ℂ) : T (q+1)=T q := by
    have H := congrArg (fun k : ℂ→NewtonFrameVec => deriv k q)
      (funext (newtonLiftEmbedding_deck Z.k))
    change deriv (fun x : ℂ => newtonLiftEmbedding Z.k (x+1)) q =
      deriv (fun x : ℂ => newtonLiftEmbedding Z.k x+newtonTangentUnit) q at H
    rwa [deriv_comp_add_const,deriv_add_const] at H
  have hTR (q : ℂ) (hq : q∈fourierStrip t) : T (conj q)=star (T q) := by
    let j : fourierStrip t := ⟨q,hq⟩
    exact ((Z.tangent (newtonConjPoint t j)).deriv).trans
      ((hZ.2.1 j).trans ((congrArg star (Z.tangent j).deriv).symm))
  have hΓR := slowPhaseFactor_real (m:=m) (δ:=δ) hY.2.2.2.2 (Y.embedding_real hY) hF
  have hTD := (newtonLiftEmbedding_differentiable Z.k).deriv (isOpen_fourierStrip t)
  have hf : NewtonStripSample t f (2*M*d) := by
    refine ⟨?_,?_,?_⟩
    · exact (((slowPhaseFactor_differentiable ht.le x.2.2.2.2 Y.k F.P).mul hTD.snd.snd).div
        hTD.fst hNZ).neg
    · intro q _
      unfold f Γ
      rw [slowPhaseFactor_periodic,hTP]
    · intro q hq
      rw [show ‖f q‖=‖Γ q‖*‖(T q).2.2‖/‖(T q).1‖ by simp [f]]
      apply (div_le_iff₀ (norm_pos_iff.mpr (hNZ q hq))).mpr
      calc
        ‖Γ q‖*‖(T q).2.2‖ ≤ M*d := mul_le_mul (hFactor q hq) (h₂ q hq) (norm_nonneg _) hM
        _ = (2*M*d)*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hN q hq) (by positivity)
  have hfR (q : ℂ) (hq : q∈fourierStrip t) : f (conj q)=conj (f q) := by
    unfold f
    rw [hTR q hq,show Γ (conj q)=conj (Γ q) from hΓR q,map_neg,map_div₀,map_mul]
    rfl
  obtain ⟨u',hu',hsize,_,hscale⟩ :=
    exists_analytic_corrected_log_scale ht₀ u hu hf (by positivity) hSmall hfR
  have hUExact (θ : ℝ) : U θ=physicalDirectionOfNewton (T (θ:ℂ)) := by
    have h := (restored_gauge_embedding_hasDerivAt C Y Z ht hSource hTrace (z θ)).deriv
    exact congrArg (fun j : NewtonFrameVec => physicalDirectionOfNewton j) h.symm
  have hVphase (θ : ℝ) : (g (P θ) (v θ)).1=Complex.exp (u.val (z θ))*Γ (θ:ℂ) := by
    have he : (v θ).1=0 := rfl
    have hs : P θ∈C.source := hSource _ (z θ).property
    have hPhase := gaugeDerivativeState_phase_of_zero C hs he
    have hk := Y.lift (θ:ℂ) ((z θ).property.trans ht)
    have hΓ (q : ℂ) : Γ q=referenceGaugeSlope m δ x.2.2.2.2 (newtonLiftEmbedding Y.k q).1 *
        Complex.cos (gaugeCircleFrequency*(newtonLiftEmbedding Y.k q).2.1)*stripExtend F.P.val q := rfl
    have hPz : stripExtend F.P.val (θ:ℂ)=F.P.val (z θ) := stripExtend_apply _ (z θ).property
    rw [hPhase,hΓ,hPz]
    change referenceGaugeSlope m δ x.2.2.2.2 (x.traceLift (θ:ℂ)).1 *
      Complex.cos (gaugeCircleFrequency*(x.traceLift (θ:ℂ)).2.1) *
      (Complex.exp (u.val (z θ))*F.P.val (z θ)) = _
    rw [←hk]
    ring
  refine ⟨fun θ => ?_,fun θ => ?_,u',hu',hsize,fun θ => ?_⟩
  · change 0<(U θ).1.1.1
    rw [hUExact]
    exact (by norm_num : (0:ℝ)<1/2).trans_le (hRe _ (z θ).property)
  · apply (physicalDirectionOfNewton_norm_le _).trans
    have hs : P θ∈C.source := hSource _ (z θ).property
    have hTail : (g (P θ) (v θ)).2=(v θ).2 :=
      congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1)
        (complexReferenceGauge_fderiv_preserves_tail C hs (v θ,0,0))
    have hExpo : ‖Complex.exp (u.val (z θ))‖ ≤ Real.exp ‖u.val‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (u.val.norm_coe_le_norm _))
    have hMF : M ≤ max M 1 := le_max_left _ _
    have h₁F : (1:ℝ) ≤ max M 1 := le_max_right _ _
    change max ‖(g (P θ) (v θ)).1‖ ‖(g (P θ) (v θ)).2‖≤_
    rw [hVphase,hTail,norm_mul]
    refine max_le ?_ ?_
    · rw [mul_comm ‖Complex.exp (u.val (z θ))‖]
      exact mul_le_mul ((hFactor (θ:ℂ) (z θ).property).trans hMF) hExpo (norm_nonneg _)
        (le_trans (by norm_num) h₁F)
    · have hP₁ : ‖F.P.val (z θ)‖≤1 :=
        ((F.P.val.norm_coe_le_norm (z θ)).trans F.small).trans (by norm_num)
      change max ‖Complex.exp (u.val (z θ))*F.P.val (z θ)‖ ‖Complex.exp (u.val (z θ))‖≤_
      rw [norm_mul]
      have hExM := hExpo.trans (le_mul_of_one_le_left (Real.exp_pos _).le h₁F)
      exact max_le ((mul_le_of_le_one_right (norm_nonneg _) hP₁).trans hExM) hExM
  · rw [hscale,physicalPhaseZero_height]
    have hs : P θ∈C.source := hSource _ (z θ).property
    have hTail := gaugeDerivativeState_slow C hs (v θ)
    have hVHeight : (V θ).1.1.2=Real.exp (newtonRealAxis u θ) := by
      change ((g (P θ) (v θ)).2.2).re=_
      rw [hTail,newtonRealAxis_apply ht₀]
      change (Complex.exp (u.val (z θ))).re=_
      have hu₀ : (u.val (z θ)).im=0 := newtonStripReal_value ht₀ hu θ
      rw [Complex.exp_re,hu₀,Real.cos_zero,mul_one]
    have hvp : (V θ).1.1.1=Real.exp (newtonRealAxis u θ)*(Γ (θ:ℂ)).re := by
      change ((g (P θ) (v θ)).1).re=_
      rw [hVphase θ,newtonRealAxis_apply ht₀]
      have hu₀ : (u.val (z θ)).im=0 := newtonStripReal_value ht₀ hu θ
      change _ = Real.exp (u.val (z θ)).re*(Γ (θ:ℂ)).re
      rw [Complex.mul_re,Complex.exp_re,Complex.exp_im,hu₀,Real.cos_zero,Real.sin_zero,
        mul_one,mul_zero,zero_mul,sub_zero]
    have hsT : star (T (θ:ℂ))=T (θ:ℂ) := by
      have H := hTR (θ:ℂ) (z θ).property
      rwa [Complex.conj_ofReal,eq_comm] at H
    have hsΓ : star (Γ (θ:ℂ))=Γ (θ:ℂ) := by
      have H := hΓR (θ:ℂ)
      rwa [Complex.conj_ofReal,eq_comm] at H
    have hfr :
        (f (θ:ℂ)).re= -((Γ (θ:ℂ)).re * (T (θ:ℂ)).2.2.re / (T (θ:ℂ)).1.re) := by
      unfold f
      rw [←complex_ofReal_re_eq_of_star hsΓ,
        ←complex_ofReal_re_eq_of_star (congrArg (fun j : NewtonFrameVec => j.1) hsT),
        ←complex_ofReal_re_eq_of_star (congrArg (fun j : NewtonFrameVec => j.2.2) hsT)]
      simp only [Complex.ofReal_re,←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_neg]
    change _ = (V θ).1.1.2-((V θ).1.1.1/(U θ).1.1.1)*(U θ).1.1.2
    rw [hfr,hVHeight,hvp,hUExact]
    change _ = Real.exp (newtonRealAxis u θ) -
      Real.exp (newtonRealAxis u θ) * (Γ (θ:ℂ)).re / (T (θ:ℂ)).1.re * (T (θ:ℂ)).2.2.re
    ring

#print axioms restored_gauge_corrected_log_scale

end
end CoupledNewtonData
end BasinCrisis
