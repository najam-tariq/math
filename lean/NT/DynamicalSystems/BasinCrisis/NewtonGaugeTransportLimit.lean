import NT.DynamicalSystems.BasinCrisis.NewtonGaugePerturbedAmbient
import NT.DynamicalSystems.BasinCrisis.PhysicalNewtonDifferential

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter
open scoped Topology ComplexConjugate
noncomputable section

private def phaseTailCLM : NewtonParameterizedState →L[ℂ] (ℂ × ℂ) × (ℂ × ℂ) :=
  ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))).prod
      (ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ))

theorem complexReferenceGauge_fderiv_preserves_tail {m δ : ℝ}
    (C : NewtonGaugeCoordinates m δ)
    {p : NewtonParameterizedState} (hp : p∈C.source) (v : NewtonParameterizedState) :
    phaseTail (fderiv ℂ (complexReferenceGauge m δ) p v)=phaseTail v := by
  let T := complexReferenceGauge m δ
  let f (q : NewtonParameterizedState) :=
    referenceGaugeSlope m δ q.2.2 q.1.1*gaugeFastProfile q.1.2.1
  have h : HasFDerivAt (phaseTailCLM ∘ T)
      (phaseTailCLM.comp (fderiv ℂ T p)) p :=
    phaseTailCLM.hasFDerivAt.comp p (C.phase_analytic _ hp).differentiableAt.hasFDerivAt
  have hEq : phaseTailCLM ∘ T = phaseTailCLM := by
    funext q
    change phaseTailCLM (phaseOnlyShift f q)=_
    rw [phaseOnlyShift_apply]
    rfl
  rw [hEq] at h
  exact congrArg (fun L : NewtonParameterizedState→L[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) => L v)
    (h.unique phaseTailCLM.hasFDerivAt)

def gaugeDerivativeState {m δ : ℝ} (p : NewtonParameterizedState) (v : NewtonFrameVec) :
    NewtonFrameVec :=
  (fderiv ℂ (complexReferenceGauge m δ) p (v,0,0)).1

theorem complexReferenceGauge_fderiv_state {m δ : ℝ}
    (C : NewtonGaugeCoordinates m δ) {p : NewtonParameterizedState} (hp : p∈C.source)
    (v : NewtonFrameVec) :
    fderiv ℂ (complexReferenceGauge m δ) p (v,0,0)=(gaugeDerivativeState (m:=m) (δ:=δ) p v,0,0) := by
  apply Prod.ext
  · rfl
  · exact congrArg (fun w : (ℂ × ℂ) × (ℂ × ℂ) => w.2)
      (complexReferenceGauge_fderiv_preserves_tail C hp (v,0,0))

theorem gaugeDerivativeState_slow {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)
    {p : NewtonParameterizedState} (hp : p∈C.source) (v : NewtonFrameVec) :
    (gaugeDerivativeState (m:=m) (δ:=δ) p v).2.2=v.2.2 :=
  congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1.2)
    (complexReferenceGauge_fderiv_preserves_tail C hp (v,0,0))

/-- The actual derivatives of the perturbed and transported
maps intertwine, in state directions and with the same physical
parameters. The chart keeps the slow height component. -/
theorem NewtonGaugeCoordinates.transport_first {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)
    (A : NewtonDeckAmbient) {p : NewtonParameterizedState} (hp : p∈(C.transport A).tube)
    (v : NewtonFrameVec) :
    A.first (complexReferenceGauge m δ p) (gaugeDerivativeState (m:=m) (δ:=δ) p v,0,0) =
      gaugeDerivativeState (m:=m) (δ:=δ) ((C.transport A).passiveLift p)
        ((C.transport A).first p (v,0,0)) := by
  let B := C.transport A
  let T := complexReferenceGauge m δ
  let J := ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ)
  have hp' : p∈C.transportTube A := hp
  have hpT : B.passiveLift p∈C.source := C.transport_passiveLift_mem_source A hp
  have hA : HasFDerivAt A.passiveLift ((A.first (T p)).prod J) (T p) :=
    (A.analytic _ hp'.2.1).differentiableAt.hasFDerivAt.prodMk J.hasFDerivAt
  have hB : HasFDerivAt B.passiveLift ((B.first p).prod J) p :=
    (B.analytic _ hp).differentiableAt.hasFDerivAt.prodMk J.hasFDerivAt
  have hh₁ := hA.comp p (C.phase_analytic p hp'.1).differentiableAt.hasFDerivAt
  have hh₂ := (C.phase_analytic _ hpT).differentiableAt.hasFDerivAt.comp p hB
  have hEq : T ∘ B.passiveLift =ᶠ[𝓝 p] A.passiveLift ∘ T := by
    filter_upwards [B.openTube.mem_nhds hp] with q hq
    exact C.transport_conjugacy A hq
  have hLin := hh₁.unique (hh₂.congr_of_eventuallyEq hEq.symm)
  have hV := congrArg (fun L : NewtonParameterizedState→L[ℂ] NewtonParameterizedState =>
    (L (v,0,0)).1) hLin
  change (A.first (T p)) (fderiv ℂ T p (v,0,0)) =
    (fderiv ℂ T (B.passiveLift p) (B.first p (v,0,0),0,0)).1 at hV
  rwa [complexReferenceGauge_fderiv_state C hp'.1] at hV

/-- A scaled neutral direction modulo the circle tangent
transports by the derivative of the phase chart. This preserves
the coefficient of the tangent error and the actual height
component of the scaled direction. -/
theorem NewtonGaugeCoordinates.transport_neutral_mod_tangent {m δ : ℝ}
    (C : NewtonGaugeCoordinates m δ) (A : NewtonDeckAmbient)
    {p : NewtonParameterizedState} (hp : p∈(C.transport A).tube)
    (v v' tangent : NewtonFrameVec) (k₀ : ℂ)
    (hLine : (C.transport A).first p (v,0,0)=v'+k₀ • tangent) :
    let q := (C.transport A).passiveLift p
    A.first (complexReferenceGauge m δ p) (gaugeDerivativeState (m:=m) (δ:=δ) p v,0,0) =
      gaugeDerivativeState (m:=m) (δ:=δ) q v' + k₀ • gaugeDerivativeState (m:=m) (δ:=δ) q tangent := by
  dsimp only
  rw [C.transport_first A hp,hLine]
  let G := fderiv ℂ (complexReferenceGauge m δ) ((C.transport A).passiveLift p)
  change (G (v'+k₀ • tangent,0,0)).1 = (G (v',0,0)).1 + k₀ • (G (tangent,0,0)).1
  rw [show ((v'+k₀ • tangent,0,0):NewtonParameterizedState)=(v',0,0)+k₀ • (tangent,0,0)
    by simp [Prod.mk_add_mk,Prod.smul_mk],map_add,map_smul,Prod.fst_add]
  rfl

/-- Conjugating back a transported trace leaves both physical
parameters fixed and gives the exact original ambient equation. -/
theorem NewtonGaugeCoordinates.trace_conjugacy_original {m δ s α : ℝ}
    (C : NewtonGaugeCoordinates m δ) (A : NewtonDeckAmbient)
    (x : NewtonLimitState s)
    (hTube : ∀ z : fourierStrip s, x.tracePath z∈(C.transport A).tube)
    (hOrbit : ∀ z : fourierStrip s, (C.transport A).G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ))) :
    ∀ z : fourierStrip s,
      A.passiveLift (complexReferenceGauge m δ (x.tracePath z)) =
        complexReferenceGauge m δ (x.tracePath ((z:ℂ)+(α:ℂ))) := by
  intro z
  rw [←C.transport_conjugacy A (hTube z),hOrbit]
  rfl

def readGaugePhysicalInput (u : NewtonParameterizedState) : PhysicalSheetInput :=
  physicalSheetPack (physicalReadNewton u.1) (u.2.1.re,u.2.2.re)

private theorem physicalInputNewton_star (p : PhysicalSheetInput) :
    star (physicalInputNewton p)=physicalInputNewton p := by
  rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
  simp [physicalInputNewton,Prod.star_def,Complex.conj_ofReal]

private theorem physicalInputNewton_readGaugePhysicalInput (u : NewtonParameterizedState)
    (hu : star u=u) : physicalInputNewton (readGaugePhysicalInput u)=u := by
  have ofRealRe (b : ℂ) (hb : star b=b) : (b.re:ℂ)=b := by
    have hi := Complex.conj_eq_iff_im.mp hb
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hi.symm)
  rcases u with ⟨⟨θ,x,z⟩,μ,ν⟩
  have hθ := ofRealRe θ (congrArg (fun p : NewtonParameterizedState => p.1.1) hu)
  have hx := ofRealRe x (congrArg (fun p : NewtonParameterizedState => p.1.2.1) hu)
  have hz := ofRealRe z (congrArg (fun p : NewtonParameterizedState => p.1.2.2) hu)
  have hμ := ofRealRe μ (congrArg (fun p : NewtonParameterizedState => p.2.1) hu)
  have hν := ofRealRe ν (congrArg (fun p : NewtonParameterizedState => p.2.2) hu)
  change (((θ.re:ℂ),(x.re:ℂ),(z.re:ℂ)),(μ.re:ℂ),(ν.re:ℂ))=((θ,x,z),μ,ν)
  rw [hθ,hx,hz,hμ,hν]

/-- Recover the actual real physical orbit from the gauged
analytic Newton limit, with its unmodified physical parameters
and no claim about the already-chosen real graph chart. -/
theorem NewtonGaugeCoordinates.original_physical_orbit {m δ s α : ℝ}
    (C : NewtonGaugeCoordinates m δ) {A : NewtonDeckAmbient} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (hs : 0<s) (hReal : x.Real)
    (hTube : ∀ z : fourierStrip s, x.tracePath z∈(C.transport A).tube)
    (hOrbit : ∀ z : fourierStrip s, (C.transport A).G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (L : PhysicalSheetInput→LiftState)
    (hRead : ∀ p : PhysicalSheetInput, physicalInputNewton p∈A.tube →
      L p=physicalReadNewton (A.G (physicalInputNewton p))) :
    let p (θ : ℝ) := readGaugePhysicalInput (complexReferenceGauge m δ (x.tracePath (θ:ℂ)))
    ∀ θ, physicalSheetMap L (p θ)=p (θ+α) := by
  dsimp only
  intro θ
  let z := stripRealPoint hs θ
  let T := complexReferenceGauge m δ
  let W (t : ℝ) := T (x.tracePath (t:ℂ))
  have hstar (t : ℝ) : star (W t)=W t := by
    unfold W T
    have htr := Y.physicalCircleInput_eq_trace hs hReal t
    change physicalInputNewton (Y.physicalCircleInput t)=x.tracePath (t:ℂ) at htr
    rw [←complexReferenceGauge_star,←htr,physicalInputNewton_star]
  have htrace : A.passiveLift (W θ)=W (θ+α) := by
    have h := C.trace_conjugacy_original A x hTube hOrbit z
    change A.passiveLift (T (x.tracePath (θ:ℂ))) = T (x.tracePath ((θ:ℂ)+(α:ℂ))) at h
    simpa only [W,Complex.ofReal_add] using h
  have hpass (t : ℝ) : (W t).2=(x.tracePath (t:ℂ)).2 := by
    let f (q : NewtonParameterizedState) :=
      referenceGaugeSlope m δ q.2.2 q.1.1*gaugeFastProfile q.1.2.1
    change (phaseOnlyShift f (x.tracePath (t:ℂ))).2=_
    rw [phaseOnlyShift_apply]
  have hparams : (W θ).2=(W (θ+α)).2 := (hpass θ).trans (hpass (θ+α)).symm
  have hReadW : L (readGaugePhysicalInput (W θ))=physicalReadNewton (A.G (W θ)) := by
    have hE := physicalInputNewton_readGaugePhysicalInput (W θ) (hstar θ)
    have hp : W θ∈A.tube := (hTube z).2.1
    have h := hRead (readGaugePhysicalInput (W θ)) (hE.symm ▸ hp)
    rwa [hE] at h
  have he : A.G (W θ)=(W (θ+α)).1 := congrArg (fun q : NewtonParameterizedState => q.1) htrace
  change physicalSheetMap L (readGaugePhysicalInput (W θ))=readGaugePhysicalInput (W (θ+α))
  rw [show physicalSheetMap L (readGaugePhysicalInput (W θ)) =
    physicalSheetPack (L (readGaugePhysicalInput (W θ))) ((W θ).2.1.re,(W θ).2.2.re) from rfl,
    hReadW,he,hparams]
  rfl

#print axioms NewtonGaugeCoordinates.transport_first
#print axioms NewtonGaugeCoordinates.transport_neutral_mod_tangent
#print axioms gaugeDerivativeState_slow
#print axioms NewtonGaugeCoordinates.trace_conjugacy_original
#print axioms NewtonGaugeCoordinates.original_physical_orbit

end
end CoupledNewtonData
end BasinCrisis
