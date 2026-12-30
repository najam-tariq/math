import Witness.LanfordLeftConjugacyTest
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

namespace FeigenbaumTangency
open Set Function
noncomputable section

private def restrictOld : (ℝ→ℝ) →ₗ[ℝ] OldRealInterval → ℝ where
  toFun f x := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evenPart : (ℝ→ℝ) →ₗ[ℝ] (ℝ→ℝ) where
  toFun f x := (1/2)*(f x+f (-x))
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem evenPart_even (f : ℝ→ℝ) : Function.Even (evenPart f) := by
  intro x
  change (1/2:ℝ)*(f (-x)+f (- -x))=(1/2)*(f x+f (-x))
  rw [neg_neg,add_comm (f (-x))]

private theorem evenPart_eq {f : ℝ→ℝ} (he : Function.Even f) : evenPart f=f := by
  funext x
  change (1/2:ℝ)*(f x+f (-x))=f x
  rw [he]
  ring

private theorem evenPart_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (evenPart f) :=
  contDiff_const.mul (hf.add (hf.comp contDiff_id.neg))

private theorem evenPart_finiteJetBound {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    {m : ℕ} {E : ℝ} (hJ : FiniteJetBound m f (Icc (-1:ℝ) 1) E) :
    FiniteJetBound m (evenPart f) (Icc (-1:ℝ) 1) E := by
  intro j hj x hx
  have hx' : -x∈Icc (-1:ℝ) 1 := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hj' : (j:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hf' : ContDiff ℝ shapeSmoothOrder (fun y : ℝ => f (-y)) := hf.comp contDiff_id.neg
  change |iteratedDeriv j (fun y => (1/2:ℝ)*(f y+f (-y))) x|≤E
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_add (hf.of_le hj').contDiffAt
    (hf'.of_le hj').contDiffAt,iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith only [hJ j hj x hx,hJ j hj (-x) hx']

/-- Algebraic extension on the physical restriction space. Its value on smooth
normalized even directions is exactly the bounded completed-jet functional. -/
private theorem exists_old_restriction_normal (L : CompletedOldRealJets 4→L[ℝ] ℝ) :
    ∃ P : (OldRealInterval → ℝ) →ₗ[ℝ] ℝ, ∀ h : oldSmoothEvenDirections,
      P (restrictOld h.val)=L (oldRealJetDense 4 h) := by
  let R := restrictOld.comp oldSmoothEvenDirections.subtype
  let Q := L.toLinearMap.comp (oldRealJetDense 4)
  have hker : R.ker≤Q.ker := by
    intro h hh
    have hh₀ : R h=0 := hh
    have hz : EqOn h.val ((0:oldSmoothEvenDirections).val) (Icc (-1:ℝ) 1) := by
      intro x hx
      exact congrFun hh₀ ⟨x,hx⟩
    change L (oldRealJetDense 4 h)=0
    rw [oldRealJetDense_eq_of_eqOn 4 h 0 hz,map_zero,map_zero]
  let Q' := (R.ker.liftQ Q hker).comp R.quotKerEquivRange.symm.toLinearMap
  obtain ⟨P,hP⟩ := Q'.exists_extend
  refine ⟨P,fun h => ?_⟩
  let r : LinearMap.range R := ⟨R h,⟨h,rfl⟩⟩
  have he := LinearMap.congr_fun hP r
  change P (restrictOld h.val) = R.ker.liftQ Q hker (R.quotKerEquivRange.symm r) at he
  rw [R.quotKerEquivRange_symm_apply_image] at he
  exact he

/-- The spectral normal supplies precisely the map-normal data needed for
the tangency construction, with no assumed smooth nonlinear defining level. -/
theorem LanfordBranchSetup.mapNormal_of_spectral_tests
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (hOne : (1:ℝ)∈realFeigenbaumCantor F a)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) {lam : ℝ} (hLam : 1<lam)
    (hLeft : ∀ z, L (B.realJetLinearReturn 4 z)=lam*L z)
    (e : WienerCoeffs) (he : L (oldCoeffJetLinear e)=1) :
    ∃ P : (ℝ→ℝ) →ₗ[ℝ] ℝ,
      FeigenbaumMapNormalData F (realFeigenbaumCantor F a) P 4 ∧
      ∀ h : oldSmoothEvenDirections, P h.val=L (oldRealJetDense 4 h) := by
  obtain ⟨R,hR⟩ := exists_old_restriction_normal L
  let P := R.comp (restrictOld.comp ((normalizedMapTangent F).comp evenPart))
  have hEq {f g : ℝ→ℝ} (h : EqOn f g (Icc (-1:ℝ) 1)) : P f=P g := by
    change R (restrictOld (normalizedMapTangent F (evenPart f))) =
        R (restrictOld (normalizedMapTangent F (evenPart g)))
    apply congrArg R
    funext x
    apply (normalizedMapTangent_on_old (F:=F) ?_) x.property
    intro y hy
    have hn : -y∈Icc (-1:ℝ) 1 := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    change (1/2:ℝ)*(f y+f (-y))=(1/2)*(g y+g (-y))
    rw [h hy,h hn]
  have hAgree (h : oldSmoothEvenDirections) : P h.val=L (oldRealJetDense 4 h) := by
    change R (restrictOld (normalizedMapTangent F (evenPart h.val)))=_
    rw [evenPart_eq h.property.2.1,normalizedMapTangent_eq_self h.property.2.2]
    exact hR h
  refine ⟨P,⟨?_,?_,fun _ _ => hEq,?_,?_⟩,hAgree⟩
  · obtain ⟨M,hM,hJet⟩ := normalizedMapTangent_jetBound F B.branch.smoothF 4
    obtain ⟨C,hC,hBound⟩ := @ContinuousLinearMap.bound ℝ ℝ (CompletedOldRealJets 4) ℝ
      (completedOldRealJetSubmodule 4).normedAddCommGroup.toSeminormedAddCommGroup
      inferInstance inferInstance inferInstance (completedOldRealJets_normedSpace 4)
      inferInstance (RingHom.id ℝ) inferInstance L
    have hM' : 0≤M := by linarith only [hM]
    refine ⟨C*M,mul_nonneg hC.le hM',fun f hf E hE hJ => ?_⟩
    let h : oldSmoothEvenDirections := ⟨normalizedMapTangent F (evenPart f),
      normalizedMapTangent_smooth B.branch.smoothF (evenPart_smooth hf),
      normalizedMapTangent_even B.chart.evenF (evenPart_even f),
      normalizedMapTangent_zero B.branch.critical_value⟩
    have hp : P f=L (oldRealJetDense 4 h) := hR h
    have hbig := hJet _ (evenPart_smooth hf) _ hE (evenPart_finiteJetBound hf hJ)
    have hNorm : ‖oldRealJetDense 4 h‖≤M*E :=
      (oldRealFullJet_norm_iff 4 h.val h.property.1 (mul_nonneg hM' hE)).2 hbig
    rw [hp,←Real.norm_eq_abs,mul_assoc]
    exact (hBound _).trans (mul_le_mul_of_nonneg_left hNorm hC.le)
  · let f := oldCoeffSmoothDirection e
    refine ⟨f.val,f.property.1,f.property.2.1,?_⟩
    rw [hAgree]
    exact fun h => zero_ne_one (h.symm.trans he)
  · intro k O hk hO hK hkO
    let w := B.postcompositionBumpDirection hk (hkO (hK hOne))
    change P w.val=0
    rw [hAgree]
    exact B.left_normal_vanishes_on_cantor_bumps hFixed hOne L (by linarith only [hLam]) hLeft hk hO hK hkO
  · intro v hv ho
    let w := endpointNormalizedOdd v
    have hw : ContDiff ℝ shapeSmoothOrder w := hv.sub (contDiff_const.mul contDiff_id)
    have hwo : IsOddField w := by
      intro x
      unfold w endpointNormalizedOdd
      rw [ho,mul_neg]
      ring
    have hw1 : w 1=0 := by simp [w,endpointNormalizedOdd]
    let hm := B.oddConjugacyDirection hw hwo hw1
    have hEven : Function.Even (oddInfinitesimalConjugacy F v) := by
      intro x
      unfold oddInfinitesimalConjugacy
      rw [B.chart.evenF,even_derivative_odd B.chart.evenF,ho,neg_mul_neg]
    change P (oddInfinitesimalConjugacy F v)=0
    change R (restrictOld (normalizedMapTangent F (evenPart (oddInfinitesimalConjugacy F v))))=0
    rw [evenPart_eq hEven,normalizedMapTangent_oddInfinitesimalConjugacy B.branch.critical_value ho]
    change R (restrictOld hm.val)=0
    rw [hR hm]
    exact B.left_normal_vanishes_on_odd_conjugacy hFixed L hLam hLeft hw hwo hw1

#print axioms LanfordBranchSetup.mapNormal_of_spectral_tests
end
end FeigenbaumTangency
