import NT.DynamicalSystems.BasinCrisis.PhysicalSheetCriticalCircle
import Mathlib.Analysis.Complex.RealDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Function
open scoped Topology
noncomputable section

def physicalInputNewtonCLM : PhysicalSheetInput →L[ℝ] NewtonParameterizedState :=
  let E := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let X := ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ
  let Q := (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp E
  let R := (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ)).comp E
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let s := ContinuousLinearMap.snd ℝ ℝ ℝ
  let C := Complex.ofRealCLM
  ((C.comp (f.comp Q)).prod ((C.comp X).prod (C.comp (s.comp Q)))).prod
    ((C.comp (f.comp R)).prod (C.comp (s.comp R)))

def physicalFromNewtonCLM : NewtonParameterizedState →L[ℝ] PhysicalSheetInput :=
  let E := ContinuousLinearMap.fst ℝ NewtonFrameVec (ℂ × ℂ)
  let P := ContinuousLinearMap.snd ℝ NewtonFrameVec (ℂ × ℂ)
  let Q := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).comp E
  let R := (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp E
  let f := ContinuousLinearMap.fst ℝ ℂ ℂ
  let s := ContinuousLinearMap.snd ℝ ℂ ℂ
  let C := Complex.reCLM
  (((C.comp Q).prod (C.comp (s.comp R))).prod ((C.comp (f.comp P)).prod (C.comp (s.comp P)))).prod
    (C.comp (f.comp R))

def physicalDirectionOfNewton : NewtonFrameVec →L[ℝ] PhysicalSheetInput :=
  physicalFromNewtonCLM.comp (ContinuousLinearMap.inl ℝ NewtonFrameVec (ℂ × ℂ))

theorem physicalDirectionOfNewton_norm_le (v : NewtonFrameVec) :
    ‖physicalDirectionOfNewton v‖ ≤ ‖v‖ := by
  change max (max (max |v.1.re| |v.2.2.re|) (max |(0:ℂ).re| |(0:ℂ).re|)) |v.2.1.re| ≤
    max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖)
  refine max_le (max_le (max_le ((Complex.abs_re_le_norm _).trans (le_max_left _ _))
    ((Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans (le_max_right _ _)))) ?_) ?_
  · simp only [Complex.zero_re,abs_zero,max_self]
    positivity
  · exact (Complex.abs_re_le_norm _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem physicalDirectionOfNewton_scale (b : ℂ) (v : NewtonFrameVec) (hv : star v = v) :
    physicalDirectionOfNewton (b • v) = b.re • physicalDirectionOfNewton v := by
  have h (a : ℂ) (ha : star a = a) : (b*a).re = b.re*a.re := by
    have ha' := Complex.conj_eq_iff_im.mp ha
    simp [Complex.mul_re,ha']
  have h₁ : star v.1=v.1 := congrArg Prod.fst hv
  have h₂ : star v.2.1=v.2.1 := congrArg (fun a : NewtonFrameVec => a.2.1) hv
  have h₃ : star v.2.2=v.2.2 := congrArg (fun a : NewtonFrameVec => a.2.2) hv
  change ((((b*v.1).re,(b*v.2.2).re),(0,0)),(b*v.2.1).re) =
    (((b.re*v.1.re,b.re*v.2.2.re),(b.re*0,b.re*0)),b.re*v.2.1.re)
  rw [h _ h₁,h _ h₂,h _ h₃,mul_zero]

theorem physicalInputNewton_direction (v : NewtonFrameVec) (hv : star v=v) :
    physicalInputNewtonCLM (physicalDirectionOfNewton v) = (v,0,0) := by
  have hh (a : ℂ) (ha : star a=a) : (a.re:ℂ)=a := by
    have he := Complex.conj_eq_iff_im.mp ha
    apply Complex.ext <;> simp [he]
  have h₁ : star v.1=v.1 := congrArg Prod.fst hv
  have h₂ : star v.2.1=v.2.1 := congrArg (fun a : NewtonFrameVec => a.2.1) hv
  have h₃ : star v.2.2=v.2.2 := congrArg (fun a : NewtonFrameVec => a.2.2) hv
  change (((v.1.re:ℂ),(v.2.1.re:ℂ),(v.2.2.re:ℂ)),0,0) = (v,0,0)
  rw [hh _ h₁,hh _ h₂,hh _ h₃]

set_option backward.isDefEq.respectTransparency false in
/-- Real restriction of the complex derivative of the same germ.
The passive differentials in both physical directions vanish. -/
theorem physicalSheetMap_fderiv_read_germ {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    {p : PhysicalSheetInput} (hp : physicalInputNewton p ∈ A.tube)
    (hSame : L =ᶠ[𝓝 p] fun q => physicalReadNewton (A.G (physicalInputNewton q)))
    (v : NewtonFrameVec) (hv : star v=v) :
    fderiv ℝ (physicalSheetMap L) p (physicalDirectionOfNewton v) =
      physicalDirectionOfNewton (A.first (physicalInputNewton p) (v,0,0)) := by
  let E := physicalInputNewtonCLM
  let Q := physicalFromNewtonCLM
  let R := ContinuousLinearMap.snd ℝ NewtonFrameVec (ℂ × ℂ)
  let a := fun q : NewtonParameterizedState => (A.G q,q.2)
  have hA := (A.analytic.differentiableOn.differentiableAt (A.openTube.mem_nhds hp)).hasFDerivAt
  have hAr : HasFDerivAt A.G ((A.first (E p)).restrictScalars ℝ) (E p) := hA.restrictScalars ℝ
  have ha : HasFDerivAt a (((A.first (E p)).restrictScalars ℝ).prod R) (E p) :=
    hAr.prodMk R.hasFDerivAt
  have hh := (Q.hasFDerivAt.comp p (ha.comp p E.hasFDerivAt))
  have he : (Q ∘ a ∘ E) =ᶠ[𝓝 p] physicalSheetMap L := by
    filter_upwards [hSame] with j hj
    change L j=physicalReadNewton (A.G (physicalInputNewton j)) at hj
    unfold physicalSheetMap physicalSheetForwardCenter
    rw [hj]
    rfl
  have hd := (hh.congr_of_eventuallyEq he.symm).fderiv
  rw [hd]
  change Q (A.first (E p) (E (physicalDirectionOfNewton v) ), R (E (physicalDirectionOfNewton v))) = _
  rw [show E (physicalDirectionOfNewton v) = (v,0,0) from physicalInputNewton_direction v hv]
  rfl

theorem physicalSheetMap_fderiv_read {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    (hSame : ∀ p : PhysicalSheetInput, physicalInputNewton p ∈ A.tube →
      L p = physicalReadNewton (A.G (physicalInputNewton p)))
    {p : PhysicalSheetInput} (hp : physicalInputNewton p ∈ A.tube)
    (v : NewtonFrameVec) (hv : star v=v) :
    fderiv ℝ (physicalSheetMap L) p (physicalDirectionOfNewton v) =
      physicalDirectionOfNewton (A.first (physicalInputNewton p) (v,0,0)) := by
  apply physicalSheetMap_fderiv_read_germ hp _ v hv
  filter_upwards [physicalInputNewtonCLM.continuous.continuousAt.preimage_mem_nhds
    (A.openTube.mem_nhds hp)] with j hj
  exact hSame j hj

set_option backward.isDefEq.respectTransparency false in
/-- The real derivative of the physical circle is exactly the real
readback of its complex embedding derivative; the parameters are fixed. -/
theorem NewtonLimitState.AnalyticRead.physicalCircleInput_hasDerivAt
    {s : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    {t : ℝ} {v : NewtonFrameVec} (h : HasDerivAt (newtonLiftEmbedding Y.k) v (t:ℂ)) :
    HasDerivAt Y.physicalCircleInput (physicalDirectionOfNewton v) t := by
  let Q := physicalDirectionOfNewton
  have hf : HasDerivAt (fun u : ℝ => (u:ℂ)) (1:ℂ) t := by
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hres : HasFDerivAt (newtonLiftEmbedding Y.k)
      ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) (t:ℂ) :=
    h.hasFDerivAt.restrictScalars ℝ
  have hh := hres.comp_hasDerivAt t hf
  have hh' := Q.hasFDerivAt.comp_hasDerivAt t hh
  change HasDerivAt (fun u : ℝ => Q (newtonLiftEmbedding Y.k (u:ℂ))) (Q ((1:ℂ) • v)) t at hh'
  rw [one_smul] at hh'
  have hh'' := hh'.add_const (((0,0),(x.2.2.2.1.re,x.2.2.2.2.re)),0)
  refine hh''.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => ?_))
  unfold NewtonLimitState.AnalyticRead.physicalCircleInput physicalSheetPack
    NewtonLimitState.AnalyticRead.physicalCircle physicalReadNewton
  change _ = (_, _)
  simp [Q,physicalDirectionOfNewton,physicalFromNewtonCLM]

#print axioms physicalSheetMap_fderiv_read_germ
#print axioms physicalSheetMap_fderiv_read
#print axioms NewtonLimitState.AnalyticRead.physicalCircleInput_hasDerivAt

end
end CoupledNewtonData
end BasinCrisis
