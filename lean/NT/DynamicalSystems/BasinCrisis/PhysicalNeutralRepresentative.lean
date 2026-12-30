import NT.DynamicalSystems.BasinCrisis.PhysicalSheetQuotient
import NT.DynamicalSystems.BasinCrisis.PhysicalNormalizedHeight

namespace BasinCrisis
namespace CoupledNewtonData

open Function
noncomputable section

/-- Remove the component in the direction of the actual circle
tangent, using the physical phase coordinate. -/
def physicalPhaseZero (V U : PhysicalSheetInput) : PhysicalSheetInput :=
  V-(V.1.1.1/U.1.1.1) • U

theorem physicalPhaseZero_phase {U V : PhysicalSheetInput} (h : U.1.1.1 ≠ 0) :
    (physicalPhaseZero V U).1.1.1 = 0 := by
  change V.1.1.1-(V.1.1.1/U.1.1.1)*U.1.1.1=0
  rw [div_mul_cancel₀ _ h,sub_self]

theorem physicalPhaseZero_height (U V : PhysicalSheetInput) :
    (physicalPhaseZero V U).1.1.2 =
      V.1.1.2-(V.1.1.1/U.1.1.1)*U.1.1.2 := rfl

/-- Subtracting an arbitrary multiple of the tangent keeps the
neutral transport equation modulo the tangent. -/
theorem physicalPhaseZero_transport
    {U V U' V' : PhysicalSheetInput} {M : PhysicalSheetInput →L[ℝ] PhysicalSheetInput}
    {c : ℝ} (hU : M U=U') (hV : M V=V'+c • U') :
    ∃ b : ℝ, M (physicalPhaseZero V U)=physicalPhaseZero V' U'+b • U' := by
  refine ⟨c-V.1.1.1/U.1.1.1+V'.1.1.1/U'.1.1.1,?_⟩
  rw [physicalPhaseZero,physicalPhaseZero,map_sub,map_smul,hV,hU,add_smul,sub_smul]
  abel

set_option maxHeartbeats 1400000 in
/-- A neutral direction for the actual rotating circle gives unit
height derivative on a smooth physical sheet, with the scale taken
from its phase-zero representative rather than the incoming vector. -/
theorem PhysicalSmoothZeroSheet.unit_height_of_neutral_direction
    {L : PhysicalSheetInput→LiftState} {w τ α : ℝ} (S : PhysicalSmoothZeroSheet L w τ)
    (hL : ContDiff ℝ 3 L) (hτ : 0 ≤ τ)
    {K U V : ℝ→PhysicalSheetInput} {phase : ℝ ≃ₜ ℝ} {M : ℝ}
    (hGraph : ∀ θ, (K θ).2=S.graph (K θ).1)
    (hOrbit : ∀ θ, physicalSheetMap L (K θ)=K (θ+α))
    (hPhase : ∀ θ, (K θ).1.1.1=phase θ)
    (hDeriv : ∀ θ, HasDerivAt K (U θ) θ)
    (hU : ∀ θ, (U θ).1.1.1 ≠ 0)
    (hCarry : ∀ θ, ∃ b : ℝ, fderiv ℝ (physicalSheetMap L) (K θ) (V θ)=
      V (θ+α)+b • U (θ+α))
    (hPassive : ∀ θ, (V θ).1.2=(0,0) ∧ (U θ).1.2=(0,0))
    (hBound : ∀ θ, ‖V θ‖ ≤ M)
    (hHeight : ∀ θ, 0 < (physicalPhaseZero (V θ) (U θ)).1.1.2)
    (hSmooth : Differentiable ℝ (fun θ => (physicalPhaseZero (V θ) (U θ)).1.1.2)) :
    let σ := fun θ => (physicalPhaseZero (V θ) (U θ)).1.1.2
    let Z := sheetZeroCoords S.graph
    let T := sheetCoordinateMap (physicalSheetMap L) S.graph
    ∀ θ, HasDerivAt (fun y : ℝ => physicalNormalizedHeight phase (fun t => (K t).1.1.2)
        σ (T (Z (K θ)+y • (((0,σ θ),(0,0)),0)))) 1 0 := by
  dsimp only
  let W := fun t => physicalPhaseZero (V t) (U t)
  let σ := fun t => (W t).1.1.2
  let Z := sheetZeroCoords S.graph
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  let J := Z ∘ K
  let Uc := fun t => S.push (K t) (U t)
  let Wc := fun t => S.push (K t) (W t)
  have hTangent (t : ℝ) : (Uc t).2 = 0 :=
    S.push_curve_tangent hGraph (hDeriv t)
  choose b hb using hCarry
  have hVOn (θ : ℝ) : (S.push (K θ) (V θ)).2=0 := by
    let f := fun n : ℕ => θ+(n:ℝ)*α
    have he (n : ℕ) : f (n+1)=f n+α := by
      dsimp only [f]
      push_cast
      ring
    have hh := S.bounded_quotient_on_sheet hL hτ (K ∘ f) (V ∘ f)
      (fun n => b (f (n-1)) • U (f n)) M
      (fun n => hGraph (f n)) ?_ ?_ ?_ (fun n => hBound (f n)) 0
    · simpa only [Function.comp_apply,f,Nat.cast_zero,zero_mul,add_zero] using hh
    · intro n
      simpa only [Function.comp_apply,he] using (hOrbit (f n)).symm
    · intro n
      simp only [Function.comp_apply,Nat.add_sub_cancel,he, hb]
    · intro n
      change ((fderiv ℝ (sheetZeroCoords S.graph) (K (f n)))
        (b (f (n-1)) • U (f n))).2 = 0
      rw [map_smul]
      change b (f (n-1)) * (Uc (f n)).2 = 0
      rw [hTangent,mul_zero]
  have hCenter {t : ℝ} (q : PhysicalSheetInput) : (S.push (K t) q).1=q.1 := by
    rw [S.push_apply]
  have hVertical (t : ℝ) : Wc t=(((0,σ t),(0,0)),0) := by
    apply Prod.ext
    · rw [show (Wc t).1=(W t).1 from hCenter _]
      exact Prod.ext (Prod.ext (physicalPhaseZero_phase (hU t)) rfl)
        (by change (V t).1.2-((V t).1.1.1/(U t).1.1.1) • (U t).1.2=(0,0)
            rw [(hPassive t).1,(hPassive t).2]; simp; rfl)
    · change ((fderiv ℝ (sheetZeroCoords S.graph) (K t)) (V t-((V t).1.1.1/(U t).1.1.1) • U t)).2=0
      rw [map_sub,map_smul]
      change (S.push (K t) (V t)).2-((V t).1.1.1/(U t).1.1.1)*(Uc t).2=0
      rw [hVOn,hTangent,mul_zero,sub_zero]
  have hDiffZ : Differentiable ℝ Z := by
    have hh := S.smooth.differentiable (by norm_num)
    unfold Z sheetZeroCoords
    fun_prop
  have hDiffT := (S.straightened hL).1.differentiable (by norm_num)
  have hDU (t : ℝ) : HasDerivAt J (Uc t) t :=
    ((hDiffZ (K t)).hasFDerivAt).comp_hasDerivAt t (hDeriv t)
  have hT (t : ℝ) : T (J t)=J (t+α) := by
    change T (Z (K t))=Z (K (t+α))
    rw [← hOrbit]
    unfold T Z sheetCoordinateMap sheetGraphCoords sheetZeroCoords
    simp only [Function.comp_apply,sub_add_cancel]
  intro θ
  have hUCarry : fderiv ℝ (physicalSheetMap L) (K θ) (U θ)=U (θ+α) := by
    have hh := ((physicalSheetMap_contDiff hL).differentiable (by norm_num) (K θ)).hasFDerivAt
      |>.comp_hasDerivAt θ (hDeriv θ)
    have hId : HasDerivAt (fun u : ℝ => u+α) 1 θ := (hasDerivAt_id θ).add_const α
    have hShift := (hDeriv (θ+α)).hasFDerivAt.comp_hasDerivAt θ hId
    have ee : physicalSheetMap L ∘ K = fun t => K (t+α) := funext hOrbit
    rw [ee] at hh
    exact hh.unique (by simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hShift)
  obtain ⟨c,hc⟩ := physicalPhaseZero_transport hUCarry (hb θ)
  have hWC : fderiv ℝ T (J θ) (Wc θ)=Wc (θ+α)+c • Uc (θ+α) := by
    have hh := S.push_forward hL (K θ) (W θ)
    change S.push (physicalSheetMap L (K θ))
      (fderiv ℝ (physicalSheetMap L) (K θ) (W θ)) = fderiv ℝ T (J θ) (Wc θ) at hh
    rw [hOrbit,show fderiv ℝ (physicalSheetMap L) (K θ) (W θ)=W (θ+α)+c • U (θ+α) from hc] at hh
    unfold PhysicalSmoothZeroSheet.push at hh
    rw [map_add,map_smul] at hh
    exact hh.symm
  have hSc : (fun t => (Wc t).1.1.2)=σ := by
    funext t
    rw [hVertical]
  have hh := physicalNormalizedHeight_unit_transport (hDiffT (J θ)) (hT θ) hWC hPhase
    (hDU (θ+α)) (by rw [show (Uc (θ+α)).1=(U (θ+α)).1 from hCenter _]; exact hU _)
    (by rw [hVertical]) (by rw [hSc]; exact hSmooth _) (by rw [congrFun hSc]; exact (hHeight _).ne')
  rw [hSc,hVertical θ] at hh
  exact hh

#print axioms physicalPhaseZero_transport
#print axioms PhysicalSmoothZeroSheet.unit_height_of_neutral_direction

end
end CoupledNewtonData
end BasinCrisis
