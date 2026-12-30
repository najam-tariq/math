import NT.DynamicalSystems.BasinCrisis.NewtonGaugeTransportLimit
import NT.DynamicalSystems.BasinCrisis.NewtonScaledSlowTransport

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Function Set
open scoped Topology ComplexConjugate
noncomputable section

private theorem tracePath_hasDerivAt {s t : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (ht : t < s) (z : fourierStrip t) :
    HasDerivAt x.tracePath (newtonVectorEval (newtonLiftTangent ht Y.k) z,0,0) (z:ℂ) := by
  have hh := (newtonLiftEmbedding_hasDerivAt ht Y.k z).prodMk
    (hasDerivAt_const (z:ℂ) x.2.2.2)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_fourierStrip s).mem_nhds (z.property.trans ht)] with q hq
  exact Prod.ext (Y.lift q hq).symm rfl

/-- The restored circle tangent is exactly the derivative of the
gauge applied to the gauged circle tangent. -/
theorem restored_gauge_embedding_hasDerivAt
    {m δ s t : ℝ} (C : NewtonGaugeCoordinates m δ)
    {x : NewtonLimitState s} {y : NewtonLimitState t}
    (Y : x.AnalyticRead) (Z : y.AnalyticRead) (ht : t < s)
    (hSource : ∀ z∈fourierStrip t, x.tracePath z∈C.source)
    (hTrace : ∀ z∈fourierStrip t, y.tracePath z=complexReferenceGauge m δ (x.tracePath z))
    (z : fourierStrip t) :
    HasDerivAt (newtonLiftEmbedding Z.k)
      (gaugeDerivativeState (m:=m) (δ:=δ) (x.tracePath z)
        (newtonVectorEval (newtonLiftTangent ht Y.k) z)) (z:ℂ) := by
  let T : NewtonParameterizedState→NewtonFrameVec := fun p => (complexReferenceGauge m δ p).1
  have hT := (C.phase_analytic (x.tracePath z) (hSource z z.property)).differentiableAt.hasFDerivAt
  let Q := ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)
  have hD := hT.comp_hasDerivAt (z:ℂ) (tracePath_hasDerivAt Y ht z)
  have hh : HasDerivAt (T ∘ x.tracePath)
      (gaugeDerivativeState (m:=m) (δ:=δ) (x.tracePath z)
        (newtonVectorEval (newtonLiftTangent ht Y.k) z)) (z:ℂ) :=
    Q.hasFDerivAt.comp_hasDerivAt (z:ℂ) hD
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_fourierStrip t).mem_nhds z.property] with q hq
  exact (Z.lift q hq).trans (congrArg Prod.fst (hTrace q hq))

theorem gaugeDerivativeState_real {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)
    {p : NewtonParameterizedState} (hp : p∈C.source) (hr : star p=p)
    {v : NewtonFrameVec} (hv : star v=v) :
    star (gaugeDerivativeState (m:=m) (δ:=δ) p v)=gaugeDerivativeState (m:=m) (δ:=δ) p v := by
  let T : NewtonParameterizedState→NewtonFrameVec := fun q => (complexReferenceGauge m δ q).1
  have hT := ((C.phase_analytic p hp).differentiableAt.hasFDerivAt).fst
  change HasFDerivAt T _ p at hT
  have he : (star ∘ T ∘ star)=T := by
    funext q
    change star (complexReferenceGauge m δ (star q)).1=(complexReferenceGauge m δ q).1
    rw [complexReferenceGauge_star]
    change star (star (complexReferenceGauge m δ q).1)=_
    rw [star_star]
  have hh := hT.star_star
  rw [he,hr] at hh
  have h := congrArg (fun D : NewtonParameterizedState→L[ℂ] NewtonFrameVec => D (v,0,0))
    (hh.unique hT)
  change star ((fderiv ℂ (complexReferenceGauge m δ) p (star (v,0,0))).1)=
    (fderiv ℂ (complexReferenceGauge m δ) p (v,0,0)).1 at h
  have hv' : star ((v,0,0):NewtonParameterizedState)=(v,0,0) := by simp [Prod.star_def,hv]
  rw [hv'] at h
  exact h

theorem newtonPhysicalInput_is_real (p : PhysicalSheetInput) :
    star (physicalInputNewton p)=physicalInputNewton p := by
  rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
  simp [physicalInputNewton,Prod.star_def,Complex.conj_ofReal]

set_option maxHeartbeats 2500000 in
/-- Carry the scaled direction and the circle tangent of the same
gauged Newton limit to the derivative of the actual physical lift
at the restored circle. The transported height is unchanged. -/
theorem restored_gauge_physical_neutral
    {m δ s t a α d r C₀ B : ℝ} (C : NewtonGaugeCoordinates m δ)
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    {x : NewtonLimitState s} {y : NewtonLimitState t}
    (Y : x.AnalyticRead) (Z : y.AnalyticRead)
    (jobs : NewtonUniformSeedJets (C.transport A) a α r C₀) (hsa : s ≤ a) (hRoomD : d ≤ r)
    (hRoom : dist x (newtonActiveSeed s α) ≤ d)
    (ht0 : 0 < t) (ht : t < s) (hB : 3 ≤ B)
    (hY : x.Real) (hZ : y.Real)
    (hTube : ∀ z : fourierStrip s, x.tracePath z∈(C.transport A).tube)
    (hOrbit : ∀ z : fourierStrip s, (C.transport A).G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hTrace : ∀ z∈fourierStrip t, y.tracePath z=complexReferenceGauge m δ (x.tracePath z))
    (hRead : ∀ p : PhysicalSheetInput, physicalInputNewton p∈A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p))) :
    let I := Y.admitted jobs hsa hRoomD hRoom
    let X := newtonSampledColumns I ht α
    ∀ (hy : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
      (hn : NearStripNormal t (X.normal hy).stripValues B),
    let F := X.solveSlowFrame α hy hB hn
    let u := newtonRestrict ht.le Y.logScale
    NewtonStripReal F.P → newtonSampleScaleDefect F u = 0 →
    let K := Z.physicalCircleInput
    let P := fun θ : ℝ => x.tracePath (θ:ℂ)
    let V := fun θ : ℝ => physicalDirectionOfNewton
      (gaugeDerivativeState (m:=m) (δ:=δ) (P θ) (newtonScaledSlowLift F u (stripRealPoint ht0 θ)))
    let U := fun θ : ℝ => physicalDirectionOfNewton
      (gaugeDerivativeState (m:=m) (δ:=δ) (P θ)
        (newtonVectorEval (newtonLiftTangent ht Y.k) (stripRealPoint ht0 θ)))
    (∀ θ, physicalSheetMap L (K θ)=K (θ+α)) ∧
    (∀ θ, HasDerivAt K (U θ) θ) ∧
    (∀ θ, (V θ).1.1.2=Real.exp ((u.val (stripRealPoint ht0 θ)).re)) ∧
    (∀ θ, (V θ).1.2=(0,0) ∧ (U θ).1.2=(0,0)) ∧
    ∀ θ, ∃ b : ℝ, fderiv ℝ (physicalSheetMap L) (K θ) (V θ)=V (θ+α)+b • U (θ+α) := by
  dsimp only
  intro hy hn hF hzero
  let I := Y.admitted jobs hsa hRoomD hRoom
  let X := newtonSampledColumns I ht α
  let F := X.solveSlowFrame α hy hB hn
  let u := newtonRestrict ht.le Y.logScale
  let K := Z.physicalCircleInput
  let P := fun θ : ℝ => x.tracePath (θ:ℂ)
  let g := gaugeDerivativeState (m:=m) (δ:=δ)
  let z := stripRealPoint ht0
  let v := fun θ => newtonScaledSlowLift F u (z θ)
  let e := fun θ => newtonVectorEval (newtonLiftTangent ht Y.k) (z θ)
  let V := fun θ => physicalDirectionOfNewton (g (P θ) (v θ))
  let U := fun θ => physicalDirectionOfNewton (g (P θ) (e θ))
  have hSource (q : ℂ) (hq : q∈fourierStrip t) : x.tracePath q∈C.source :=
    (hTube ⟨q,hq.trans ht⟩).1
  have hp (θ : ℝ) : physicalInputNewton (K θ)=complexReferenceGauge m δ (P θ) := by
    rw [Z.physicalCircleInput_eq_trace ht0 hZ]
    exact hTrace _ (z θ).property
  have hYp (θ : ℝ) : star (P θ)=P θ := by
    have hh := Y.physicalCircleInput_eq_trace (ht0.trans ht) hY θ
    change physicalInputNewton (Y.physicalCircleInput θ)=P θ at hh
    rw [← hh,newtonPhysicalInput_is_real]
  have hU (θ : ℝ) : HasDerivAt K (U θ) θ :=
    Z.physicalCircleInput_hasDerivAt
      (restored_gauge_embedding_hasDerivAt C Y Z ht hSource hTrace (z θ))
  have hu : NewtonStripReal u := newtonStripReal_restrict ht.le (Y.scale_real hY)
  have hv (θ : ℝ) : star (v θ)=v θ := by
    have hEx := newtonStripReal_value ht0 (newtonStripReal_exp hu) θ
    have hProd := newtonStripReal_value ht0 (newtonStripReal_mul (newtonStripReal_exp hu) hF) θ
    change ((newtonAnalyticExp u).val (z θ)).im=0 at hEx
    change ((newtonAnalyticExp u).val (z θ)*F.P.val (z θ)).im=0 at hProd
    rw [newtonAnalyticExp_eval] at hEx hProd
    exact Prod.ext (star_zero _) (Prod.ext (Complex.conj_eq_iff_im.mpr hProd)
      (Complex.conj_eq_iff_im.mpr hEx))
  have he (θ : ℝ) : star (e θ)=e θ := by
    have hE := newtonLiftTangent_real ht (Y.embedding_real hY)
    exact Prod.ext (Complex.conj_eq_iff_im.mpr (newtonStripReal_value ht0 hE.1 θ))
      (Prod.ext (Complex.conj_eq_iff_im.mpr (newtonStripReal_value ht0 hE.2.1 θ))
        (Complex.conj_eq_iff_im.mpr (newtonStripReal_value ht0 hE.2.2 θ)))
  have hId (p : PhysicalSheetInput) : readGaugePhysicalInput (physicalInputNewton p)=p := by
    rcases p with ⟨⟨⟨p,h⟩,μ,ν⟩,f⟩
    simp [readGaugePhysicalInput,physicalInputNewton,physicalSheetPack,physicalReadNewton]
  have hKP (θ : ℝ) : K θ=readGaugePhysicalInput (complexReferenceGauge m δ (P θ)) := by
    rw [← hp,hId]
  have hRot (θ : ℝ) : physicalSheetMap L (K θ)=K (θ+α) := by
    rw [hKP θ,hKP (θ+α)]
    exact C.original_physical_orbit Y (ht0.trans ht) hY hTube hOrbit L hRead θ
  refine ⟨hRot,hU,?_,fun θ => ⟨rfl,rfl⟩,?_⟩
  · intro θ
    change ((g (P θ) (v θ)).2.2).re=_
    have hmem : P θ ∈ C.source := hSource (θ:ℂ) (z θ).property
    rw [show (g (P θ) (v θ)).2.2=(v θ).2.2 from gaugeDerivativeState_slow C hmem (v θ)]
    change (Complex.exp (u.val (z θ))).re=_
    rw [Complex.exp_re,newtonStripReal_value ht0 hu θ,Real.cos_zero,mul_one]
  · intro θ
    have hIn : x.tracePath (θ:ℂ)∈(C.transport A).tube :=
      hTube (⟨(θ:ℂ),(z θ).property.trans ht⟩ : fourierStrip s)
    have hA : physicalInputNewton (K θ)∈A.tube := by rw [hp]; exact hIn.2.1
    have hD := physicalSheetMap_fderiv_read hRead hA (g (P θ) (v θ))
      (gaugeDerivativeState_real C hIn.1 (hYp θ) (hv θ))
    have hTr : newtonLiftPath I.k I.μ I.ν (z θ)=P θ := by
      exact Y.admitted_tracePath jobs hsa hRoomD hRoom (stripInclusion ht.le (z θ))
    obtain ⟨b,hb⟩ := newton_sampled_scaled_slow_transport (α:=α) I ht hy hB hn u hzero (z θ)
    have hzs : stripTranslation t α (z θ)=z (θ+α) := stripTranslation_realPoint ht0 α θ
    change (C.transport A).first (newtonLiftPath I.k I.μ I.ν (z θ)) (v θ,0,0)=
      newtonScaledSlowLift F u (stripTranslation t α (z θ))+b • newtonVectorEval X.tangent (z θ) at hb
    have hT : newtonVectorEval X.tangent (z θ)=e (θ+α) := by
      change newtonVectorEval (newtonVectorShift t α (newtonLiftTangent ht Y.k)) (z θ)=_
      rw [newtonVectorShift_eval,hzs]
    rw [hTr,hzs,hT] at hb
    have hOut : (C.transport A).passiveLift (P θ)=P (θ+α) := by
      have hh := hOrbit (⟨(θ:ℂ),(z θ).property.trans ht⟩ : fourierStrip s)
      change (C.transport A).G (P θ)=x.traceLift ((θ:ℂ)+(α:ℂ)) at hh
      unfold NewtonDeckAmbient.passiveLift P
      rw [hh,Complex.ofReal_add]
      rfl
    have hLift := C.transport_neutral_mod_tangent A hIn (v θ) (v (θ+α)) (e (θ+α)) b hb
    change A.first (complexReferenceGauge m δ (P θ)) (g (P θ) (v θ),0,0)=
      g ((C.transport A).passiveLift (P θ)) (v (θ+α))+b • g ((C.transport A).passiveLift (P θ)) (e (θ+α)) at hLift
    rw [hOut] at hLift
    have hmem : P (θ+α) ∈ C.source := hSource ((θ+α:ℝ):ℂ) (z (θ+α)).property
    have hreal : star (g (P (θ+α)) (e (θ+α)))=g (P (θ+α)) (e (θ+α)) :=
      gaugeDerivativeState_real C hmem (hYp (θ+α)) (he (θ+α))
    rw [hp,hLift,map_add,physicalDirectionOfNewton_scale b _ hreal] at hD
    exact ⟨b.re,hD⟩

#print axioms restored_gauge_embedding_hasDerivAt
#print axioms gaugeDerivativeState_real
#print axioms restored_gauge_physical_neutral

end
end CoupledNewtonData
end BasinCrisis
