import NT.DynamicalSystems.BasinCrisis.NewtonReferenceGaugeTube
import NT.DynamicalSystems.BasinCrisis.NewtonGaugeReferenceGerm

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter
open scoped Topology ComplexConjugate
noncomputable section

private theorem newtonAmbientDeck_star : star newtonAmbientDeck=newtonAmbientDeck := by
  simp [newtonAmbientDeck,newtonTangentUnit,Prod.star_def]

theorem referenceGaugeSlope_star (m δ : ℝ) (ν θ : ℂ) :
    referenceGaugeSlope m δ (star ν) (star θ)=star (referenceGaugeSlope m δ ν θ) := by
  change referenceGaugeSlope m δ (conj ν) (conj θ)=conj (referenceGaugeSlope m δ ν θ)
  unfold referenceGaugeSlope referenceGaugeD gaugeCircleFrequency
  simp only [map_add,map_sub,map_mul,map_div₀,map_pow,map_one,Complex.conj_ofReal,
    Complex.conj_ofNat,←Complex.sin_conj,←Complex.cos_conj]

theorem complexReferenceGauge_star (m δ : ℝ) (p : NewtonParameterizedState) :
    complexReferenceGauge m δ (star p)=star (complexReferenceGauge m δ p) := by
  have hψ (z : ℂ) : gaugeFastProfile (star z)=star (gaugeFastProfile z) := by
    change gaugeFastProfile (conj z)=conj (gaugeFastProfile z)
    unfold gaugeFastProfile gaugeCircleFrequency
    simp only [map_div₀,←Complex.sin_conj,map_mul,Complex.conj_ofNat,Complex.conj_ofReal]
  unfold complexReferenceGauge
  rw [star_add,star_smul,newtonAmbientDeck_star]
  change star p+(referenceGaugeSlope m δ (star p.2.2) (star p.1.1)*gaugeFastProfile (star p.1.2.1)) •
    newtonAmbientDeck=_
  rw [referenceGaugeSlope_star,hψ]
  rw [star_mul,mul_comm (star (referenceGaugeSlope m δ p.2.2 p.1.1))]

theorem complexAugmentedReference_deck (m δ ε η : ℝ) (p : NewtonParameterizedState) :
    complexAugmentedReference m δ ε η (p+newtonAmbientDeck)=
      complexAugmentedReference m δ ε η p+newtonAmbientDeck := by
  unfold complexAugmentedReference
  rw [complexLiteralReference_deck]
  simp [newtonAmbientDeck,Prod.mk_add_mk]

theorem complexAugmentedReference_star (m δ ε η : ℝ) (p : NewtonParameterizedState) :
    complexAugmentedReference m δ ε η (star p)=star (complexAugmentedReference m δ ε η p) := by
  change (complexLiteralReference m δ ε η (star p),star p.2)=_
  rw [complexLiteralReference_star]
  rfl

set_option maxHeartbeats 2200000 in
/-- One actual holomorphic reference germ along the entire strip
and compact angle set, in the repaired chart. Its value and the
complete spatial/parameter first jet on the vertical axis are
those of the zero-shear literal reference. The analytic map is
real and equivariant on its open domain. -/
theorem complexReferenceGauge_reference_ambient {m : ℝ} (hm : 1 < m)
    (δ ε η W : ℝ) {S : Set ℝ} (hS : IsCompact S) :
    ∃ A : NewtonDeckAmbient, NewtonAmbientReal A ∧
      (∀ p∈A.tube, complexReferenceGauge m δ (A.G p,p.2)=
        complexAugmentedReference m δ ε η (complexReferenceGauge m δ p)) ∧
      ∀ ν ∈ S, ∀ θ ∈ fourierStrip W, ∀ z μ : ℂ,
        let p : NewtonParameterizedState := ((θ,0,z),μ,(ν:ℂ))
        p∈A.tube ∧ A.G p=complexLiteralReference m 0 ε η p ∧
          A.first p=complexReferenceAxisJet m 0 ε θ z := by
  obtain ⟨r,hr,V,hV,hIncl,hU,hTG,hImage,J,hJ,hLeft,hRight⟩ :=
    complexReferenceGauge_uniform_analytic_inverse hm δ W hS
  let T := complexReferenceGauge m δ
  let Q := complexAugmentedReference m δ ε η
  let U := referenceGaugeTube W r V
  let U' := U ∩ star ⁻¹' U
  have hU' : IsOpen U' := hU.inter (hU.preimage continuous_star)
  have hUs : ∀ p∈U', star p∈U' := by
    intro p hp
    exact ⟨hp.2,by simpa only [mem_preimage,star_star] using hp.1⟩
  have hUd : MapsTo (fun p => p+newtonAmbientDeck) U' U' := by
    have hd : ∀ p∈U, p+newtonAmbientDeck∈U := by
      intro p hp
      change p.1.1+1∈fourierStrip W ∧ ‖p.1.2.1+0‖<r ∧ p.2.2+0∈V
      exact ⟨by simpa using strip_real_add_mem hp.1 1,by simpa using hp.2.1,by simpa using hp.2.2⟩
    intro p hp
    refine ⟨hd _ hp.1,?_⟩
    change star (p+newtonAmbientDeck)∈U
    rw [star_add,newtonAmbientDeck_star]
    exact hd _ hp.2
  let B := T '' U'
  have hT' : AnalyticOnNhd ℂ T U' := hTG.mono inter_subset_left
  have hJm : MapsTo J B U' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hLeft hx.1]
    exact hx
  have hTB : B⊆T '' U := image_mono inter_subset_left
  have hB : B=(T '' U) ∩ J ⁻¹' U' := by
    ext y
    constructor
    · intro hy
      exact ⟨hTB hy,hJm hy⟩
    · intro hy
      exact ⟨J y,hy.2,hRight hy.1⟩
  have hBopen : IsOpen B := by
    rw [hB]
    exact hJ.continuousOn.isOpen_inter_preimage hImage hU'
  have hBs : ∀ y∈B, star y∈B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [←complexReferenceGauge_star]
    exact mem_image_of_mem T (hUs _ hx)
  have hBd : MapsTo (fun y => y+newtonAmbientDeck) B B := by
    rintro _ ⟨x,hx,rfl⟩
    change complexReferenceGauge m δ x+newtonAmbientDeck∈B
    rw [←complexReferenceGauge_deck]
    exact mem_image_of_mem T (hUd hx)
  have hJs (y) (hy : y∈B) : J (star y)=star (J y) := by
    have he : star y=T (star (J y)) := by
      change star y=complexReferenceGauge m δ (star (J y))
      rw [complexReferenceGauge_star,hRight (hTB hy)]
    rw [he,hLeft (hUs _ (hJm hy)).1]
  have hJd (y) (hy : y∈B) : J (y+newtonAmbientDeck)=J y+newtonAmbientDeck := by
    have he : y+newtonAmbientDeck=T (J y+newtonAmbientDeck) := by
      change y+newtonAmbientDeck=complexReferenceGauge m δ (J y+newtonAmbientDeck)
      rw [complexReferenceGauge_deck,hRight (hTB hy)]
    rw [he,hLeft (hUd (hJm hy)).1]
  let K := Q ∘ T
  let D := U' ∩ K ⁻¹' B
  let H := J ∘ K
  have hQ : AnalyticOnNhd ℂ Q univ := fun p _ =>
    ((complexLiteralReference_analytic m δ ε η) p (mem_univ _)).prod
      ((ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ)).analyticAt p)
  have hK : AnalyticOnNhd ℂ K U' := hQ.comp hT' (mapsTo_univ _ _)
  have hD : IsOpen D := hK.continuousOn.isOpen_inter_preimage hU' hBopen
  have hH : AnalyticOnNhd ℂ H D :=
    (hJ.mono hTB).comp (hK.mono inter_subset_left) inter_subset_right
  have hKd (p) : K (p+newtonAmbientDeck)=K p+newtonAmbientDeck := by
    change complexAugmentedReference m δ ε η (complexReferenceGauge m δ (p+newtonAmbientDeck))=
      complexAugmentedReference m δ ε η (complexReferenceGauge m δ p)+newtonAmbientDeck
    rw [complexReferenceGauge_deck,complexAugmentedReference_deck]
  have hKs (p) : K (star p)=star (K p) := by
    change complexAugmentedReference m δ ε η (complexReferenceGauge m δ (star p))=
      star (complexAugmentedReference m δ ε η (complexReferenceGauge m δ p))
    rw [complexReferenceGauge_star,complexAugmentedReference_star]
  have hDd : MapsTo (fun p => p+newtonAmbientDeck) D D := fun p hp =>
    ⟨hUd hp.1,by change K (p+newtonAmbientDeck)∈B; rw [hKd]; exact hBd hp.2⟩
  let A : NewtonDeckAmbient :=
    ⟨Prod.fst ∘ H,D,hD,(fun p hp =>
      ((ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)).analyticAt (H p)).comp (hH p hp)),hDd,fun p hp => by
        change (J (K (p+newtonAmbientDeck))).1=(J (K p)).1+newtonTangentUnit
        rw [hKd,hJd _ hp.2]
        rfl⟩
  refine ⟨A,⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    change star p∈D
    refine ⟨hUs p hp.1,?_⟩
    change K (star p)∈B
    rw [hKs]
    exact hBs _ hp.2
  · intro p hp
    change (J (K (star p))).1=star (J (K p)).1
    rw [hKs,hJs _ hp.2]
    rfl
  · intro p hp
    have hInv : T (H p)=K p := hRight (hTB hp.2)
    let f (u : NewtonParameterizedState) :=
      referenceGaugeSlope m δ u.2.2 u.1.1*gaugeFastProfile u.1.2.1
    have hT₂ (u) : (T u).2=u.2 := by
      change (phaseOnlyShift f u).2=u.2
      rw [phaseOnlyShift_apply]
    have hH₂ : (H p).2=p.2 := by
      rw [←hT₂ (H p),hInv]
      exact hT₂ p
    change T ((H p).1,p.2)=K p
    rw [←hH₂]
    exact hInv
  · intro ν hν θ hθ z μ
    dsimp only
    let p : NewtonParameterizedState := ((θ,0,z),μ,(ν:ℂ))
    let z' := z-(ε:ℂ)*complexReferenceRadial z-(ε:ℂ)*μ
    let y : NewtonParameterizedState := ((θ+ν,0,z'),μ,(ν:ℂ))
    have hpU : p∈U' := by
      have hνV := hIncl (mem_image_of_mem _ hν)
      refine ⟨⟨hθ,by simpa only [p,norm_zero] using hr,hνV⟩,?_⟩
      change star p∈U
      refine ⟨?_,?_,?_⟩
      · change |(star θ).im| < W
        simpa using hθ
      · simpa only [p,Prod.star_def,star_zero,norm_zero] using hr
      · simpa only [p,Prod.star_def,Complex.star_def,Complex.conj_ofReal] using hνV
    have hθ' : θ+(ν:ℂ)∈fourierStrip W := strip_real_add_mem hθ ν
    have hyU : y∈U' := by
      have hνV := hIncl (mem_image_of_mem _ hν)
      refine ⟨⟨hθ',by simpa only [y,norm_zero] using hr,hνV⟩,?_⟩
      change star y∈U
      refine ⟨?_,?_,?_⟩
      · change |(star (θ+(ν:ℂ))).im| < W
        simpa [fourierStrip] using hθ'
      · simpa only [y,Prod.star_def,star_zero,norm_zero] using hr
      · simpa only [y,Prod.star_def,Complex.star_def,Complex.conj_ofReal] using hνV
    have hTp : T p=p := complexReferenceGauge_axis _ _ _ _ _ _
    have hTy : T y=y := complexReferenceGauge_axis _ _ _ _ _ _
    have hKp : K p=y := by
      change Q (T p)=y
      rw [hTp]
      exact complexAugmentedReference_axis_value m δ ε η θ z μ ν
    have hpD : p∈D := by
      refine ⟨hpU,?_⟩
      change K p∈B
      rw [hKp]
      exact ⟨y,hyU,hTy⟩
    have hHp : H p=y := by
      change J (K p)=y
      rw [hKp]
      exact (congrArg J hTy).symm.trans (hLeft hyU.1)
    have hA₀ : A.G p=complexLiteralReference m 0 ε η p := by
      change (H p).1=_
      rw [hHp]
      exact congrArg Prod.fst (complexAugmentedReference_axis_value m 0 ε η θ z μ ν).symm
    refine ⟨hpD,hA₀,?_⟩
    obtain ⟨F,hF₀,hFa,hFd,hFconj⟩ :=
      complex_reference_shear_free_germ m δ ε η θ z μ ν (referenceGaugeD_real_ne_zero hm ν)
    have hFy : F p=y := hF₀.trans (complexAugmentedReference_axis_value m 0 ε η θ z μ ν)
    have hFU : ∀ᶠ q in 𝓝 p, F q∈U' :=
      hFa.continuousAt.preimage_mem_nhds (hFy.symm ▸ hU'.mem_nhds hyU)
    have hEq : A.G =ᶠ[𝓝 p] Prod.fst ∘ F := by
      filter_upwards [hD.mem_nhds hpD,hFU,hFconj] with q hq hFq hTF
      have hfinal : H q=F q := by
        change J (K q)=F q
        rw [←show T (F q)=K q from hTF,hLeft hFq.1]
      exact congrArg Prod.fst hfinal
    have hJet := ((ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)).hasFDerivAt.comp p hFd)
    rw [show A.first p=fderiv ℂ A.G p from rfl,hEq.fderiv_eq]
    change fderiv ℂ ((ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)) ∘ F) p =
      complexReferenceAxisJet m 0 ε θ z
    rw [hJet.fderiv]
    rfl

#print axioms complexReferenceGauge_reference_ambient

end
end CoupledNewtonData
end BasinCrisis
