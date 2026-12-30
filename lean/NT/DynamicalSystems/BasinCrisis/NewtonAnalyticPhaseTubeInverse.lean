import NT.DynamicalSystems.BasinCrisis.NewtonReferenceShearGauge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter
open scoped Topology
noncomputable section

def phaseTail (p : NewtonParameterizedState) : (ℂ × ℂ) × (ℂ × ℂ) :=
  (p.1.2,p.2)

def phaseLine (p : NewtonParameterizedState) (θ : ℂ) : NewtonParameterizedState :=
  ((θ,p.1.2),p.2)

def phaseOnlyShift (f : NewtonParameterizedState→ℂ) (p : NewtonParameterizedState) :
    NewtonParameterizedState := p+f p • newtonAmbientDeck

theorem phaseOnlyShift_apply (f : NewtonParameterizedState→ℂ) (p : NewtonParameterizedState) :
    phaseOnlyShift f p=((p.1.1+f p,p.1.2),p.2) := by
  rcases p with ⟨⟨θ,x,z⟩,μ,ν⟩
  simp [phaseOnlyShift,newtonAmbientDeck,newtonTangentUnit,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]

theorem phaseLine_hasDerivAt (p : NewtonParameterizedState) (θ : ℂ) :
    HasDerivAt (phaseLine p) newtonAmbientDeck θ := by
  have h := (((hasDerivAt_id θ).prodMk (hasDerivAt_const θ p.1.2)).prodMk
    (hasDerivAt_const θ p.2))
  exact h

/-- A strict bound on only the phase derivative suffices for
injectivity. The other four coordinates are unchanged. -/
theorem phaseOnlyShift_injOn {f : NewtonParameterizedState→ℂ} {U : Set NewtonParameterizedState}
    (hf : AnalyticOnNhd ℂ f U)
    (hSlice : ∀ p, Convex ℝ {θ | phaseLine p θ∈U})
    {q : ℝ} (hq : q<1) (hDer : ∀ p∈U, ‖fderiv ℂ f p newtonAmbientDeck‖≤q) :
    InjOn (phaseOnlyShift f) U := by
  intro x hx y hy hxy
  have hT : phaseTail x=phaseTail y := by
    have hh := congrArg phaseTail hxy
    rwa [phaseOnlyShift_apply,phaseOnlyShift_apply] at hh
  have hT₁ : x.1.2=y.1.2 := congrArg (fun a : (ℂ × ℂ) × (ℂ × ℂ) => a.1) hT
  have hT₂ : x.2=y.2 := congrArg (fun a : (ℂ × ℂ) × (ℂ × ℂ) => a.2) hT
  have hP : phaseLine x y.1.1=y := by
    exact Prod.ext (Prod.ext rfl hT₁) hT₂
  let I : Set ℂ := {θ | phaseLine x θ∈U}
  have hx₁ : x.1.1∈I := hx
  have hy₁ : y.1.1∈I := by change phaseLine x y.1.1∈U; rwa [hP]
  have hL (θ : ℂ) (hθ : θ∈I) : HasDerivAt (f ∘ phaseLine x)
      (fderiv ℂ f (phaseLine x θ) newtonAmbientDeck) θ :=
    ((hf _ hθ).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (phaseLine_hasDerivAt x θ))
  have hNorm : ‖(f ∘ phaseLine x) x.1.1-(f ∘ phaseLine x) y.1.1‖ ≤ q*‖x.1.1-y.1.1‖ := by
    apply (hSlice x).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => (hL _ hθ).hasFDerivAt.hasFDerivWithinAt) _ hy₁ hx₁
    intro θ hθ
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact hDer _ hθ
  change ‖f x-f (phaseLine x y.1.1)‖ ≤ _ at hNorm
  rw [hP] at hNorm
  have hPhase : x.1.1+f x=y.1.1+f y := by
    have hh := congrArg (fun p : NewtonParameterizedState => p.1.1) hxy
    rwa [phaseOnlyShift_apply,phaseOnlyShift_apply] at hh
  have hEq : x.1.1-y.1.1=-(f x-f y) := by linear_combination hPhase
  rw [←norm_neg (f x-f y),←hEq] at hNorm
  have hz : ‖x.1.1-y.1.1‖=0 := by
    have hi : 0≤‖x.1.1-y.1.1‖ := norm_nonneg _
    by_contra! hh
    exact ((mul_lt_of_lt_one_left (lt_of_le_of_ne hi (Ne.symm hh)) hq).not_ge hNorm)
  exact Prod.ext (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hz)) hT₁) hT₂

private theorem phaseOnlyShift_invertible_derivative {f : NewtonParameterizedState→ℂ}
    {p : NewtonParameterizedState} (hf : AnalyticAt ℂ f p) (hd : ‖fderiv ℂ f p newtonAmbientDeck‖<1) :
    ∃ I : NewtonParameterizedState ≃L[ℂ] NewtonParameterizedState,
      HasStrictFDerivAt (phaseOnlyShift f) (I : NewtonParameterizedState →L[ℂ] NewtonParameterizedState) p := by
  let M : NewtonParameterizedState →L[ℂ] NewtonParameterizedState :=
    ContinuousLinearMap.id ℂ _+(fderiv ℂ f p).smulRight newtonAmbientDeck
  have hM : HasStrictFDerivAt (phaseOnlyShift f) M p :=
    (hasStrictFDerivAt_id p).add (hf.hasStrictFDerivAt.smul_const newtonAmbientDeck)
  have hker : ∀ v, M v=0 → v=0 := by
    intro v hv
    have e : v=-(fderiv ℂ f p v) • newtonAmbientDeck := by
      change v+(fderiv ℂ f p v) • newtonAmbientDeck=0 at hv
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hv
    let s := fderiv ℂ f p v
    have he : s= -s * (fderiv ℂ f p newtonAmbientDeck) := by
      change (fderiv ℂ f p) v=_
      nth_rw 1 [e]
      simp only [map_smul,smul_eq_mul,s]
    have hs : s=0 := by
      by_contra hn
      have h := congrArg norm he
      rw [norm_mul,norm_neg] at h
      have hp : 0<‖s‖ := norm_pos_iff.mpr hn
      exact ((mul_lt_of_lt_one_right hp hd).ne h.symm)
    rw [show fderiv ℂ f p v=0 from hs,neg_zero,zero_smul] at e
    exact e
  have hInj : Injective M := fun x y hxy => sub_eq_zero.mp (hker (x-y) (by rw [map_sub,hxy,sub_self]))
  exact ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap hInj).toContinuousLinearEquiv,hM⟩

/-- An analytic change of only the phase coordinate patches to
one analytic inverse on its whole image. The small derivative
test is along each convex phase slice, with all passive variables
and transverse coordinates held fixed. -/
theorem phaseOnlyShift_analytic_inverse_on_tube
    {f : NewtonParameterizedState→ℂ} {U : Set NewtonParameterizedState}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hSlice : ∀ p, Convex ℝ {θ | phaseLine p θ∈U})
    {q : ℝ} (hq : q<1) (hDer : ∀ p∈U, ‖fderiv ℂ f p newtonAmbientDeck‖≤q) :
    IsOpen (phaseOnlyShift f '' U) ∧
      ∃ V : NewtonParameterizedState→NewtonParameterizedState,
        AnalyticOnNhd ℂ V (phaseOnlyShift f '' U) ∧
        LeftInvOn V (phaseOnlyShift f) U ∧ RightInvOn V (phaseOnlyShift f) (phaseOnlyShift f '' U) := by
  classical
  let G := phaseOnlyShift f
  let V (y : NewtonParameterizedState) : NewtonParameterizedState :=
    if h : y∈G '' U then h.choose else 0
  have hInj := phaseOnlyShift_injOn hf hSlice hq hDer
  have hV (y) (hy : y∈G '' U) : V y∈U ∧ G (V y)=y := by
    dsimp [V]
    rw [dif_pos hy]
    exact hy.choose_spec
  have hL : LeftInvOn V G U := fun x hx =>
    hInj (hV _ (mem_image_of_mem G hx)).1 hx (hV _ (mem_image_of_mem G hx)).2
  have hR : RightInvOn V G (G '' U) := fun y hy => (hV y hy).2
  have hLocal (x) (hx : x∈U) :
      (G '' U) ∈ 𝓝 (G x) ∧ AnalyticAt ℂ V (G x) := by
    obtain ⟨I,hI⟩ := phaseOnlyShift_invertible_derivative (hf x hx) ((hDer x hx).trans_lt hq)
    let T := hI.toOpenPartialHomeomorph G
    have hT : x∈T.source := hI.mem_toOpenPartialHomeomorph_source
    have hGA : AnalyticAt ℂ G x := analyticAt_id.add ((hf x hx).smul analyticAt_const)
    have hTa : AnalyticAt ℂ T.symm (G x) := T.analyticAt_symm' hT hGA hI.hasFDerivAt.fderiv
    have hTx : T.symm (G x)=x := T.left_inv hT
    have hTU : ∀ᶠ y in 𝓝 (G x), T.symm y∈U := by
      apply hI.localInverse_continuousAt.preimage_mem_nhds
      change U∈𝓝 (T.symm (G x))
      rw [hTx]
      exact hU.mem_nhds hx
    have hTR : ∀ᶠ y in 𝓝 (G x), G (T.symm y)=y := hI.eventually_right_inverse
    have hY : (G '' U) ∈ 𝓝 (G x) := by
      filter_upwards [hTU,hTR] with y hy hyy
      exact ⟨T.symm y,hy,hyy⟩
    have hEq : V =ᶠ[𝓝 (G x)] T.symm := by
      filter_upwards [hTU,hTR] with y hy hyy
      have hp := hV y ⟨T.symm y,hy,hyy⟩
      exact hInj hp.1 hy (hp.2.trans hyy.symm)
    exact ⟨hY,hTa.congr hEq.symm⟩
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,V,?_,hL,hR⟩
  · rintro y ⟨x,hx,rfl⟩
    exact (hLocal x hx).1
  · rintro y ⟨x,hx,rfl⟩
    exact (hLocal x hx).2

#print axioms phaseOnlyShift_injOn
#print axioms phaseOnlyShift_analytic_inverse_on_tube

end
end CoupledNewtonData
end BasinCrisis
