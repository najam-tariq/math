import NT.DynamicalSystems.BasinCrisis.PhysicalSheetQuotient
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace BasinCrisis

open Filter Function
open scoped Topology
noncomputable section

/-- Height in the circle chart: subtract the height of the circle
at the physical phase and divide by the positive slow scale. -/
def physicalNormalizedHeight (phase : ℝ ≃ₜ ℝ) (H σ : ℝ→ℝ) (q : PhysicalSheetInput) : ℝ :=
  let θ := phase.symm q.1.1.1
  (q.1.1.2-H θ)/σ θ

/-- The height derivative of the chart subtracts the height
component of the phase tangent before dividing by the slow scale. -/
theorem physicalNormalizedHeight_hasDerivAt
    {phase : ℝ ≃ₜ ℝ} {H σ : ℝ→ℝ} {q : ℝ→PhysicalSheetInput} {m n θ t : ℝ}
    {v : PhysicalSheetInput}
    (hp : HasDerivAt phase m θ) (hm : m ≠ 0)
    (hH : HasDerivAt H n θ) (hσ : DifferentiableAt ℝ σ θ) (hσ0 : σ θ ≠ 0)
    (hq : HasDerivAt q v t) (hθ : (q t).1.1.1 = phase θ) (hh : (q t).1.1.2 = H θ) :
    HasDerivAt (fun y => physicalNormalizedHeight phase H σ (q y))
      ((v.1.1.2 - n * (m⁻¹ * v.1.1.1))/σ θ) t := by
  let Q := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let R := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let F := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (R.comp Q)
  let G := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (R.comp Q)
  have hqf : HasDerivAt (fun y => (q y).1.1.1) v.1.1.1 t :=
    F.hasFDerivAt.comp_hasDerivAt t hq
  have hqg : HasDerivAt (fun y => (q y).1.1.2) v.1.1.2 t :=
    G.hasFDerivAt.comp_hasDerivAt t hq
  have he : phase.symm ((q t).1.1.1)=θ := by rw [hθ,phase.symm_apply_apply]
  have hi : HasDerivAt phase.symm m⁻¹ ((q t).1.1.1) := by
    apply HasDerivAt.of_local_left_inverse phase.symm.continuous.continuousAt _ hm
      (Eventually.of_forall phase.apply_symm_apply)
    simpa only [he] using hp
  have hmid := hi.comp t hqf
  have hH' : HasDerivAt H n (phase.symm (q t).1.1.1) := by rwa [he]
  have hσ' : HasDerivAt σ (deriv σ θ) (phase.symm (q t).1.1.1) := by
    rw [he]
    exact hσ.hasDerivAt
  have hr := (hqg.sub (hH'.comp t hmid)).div (hσ'.comp t hmid)
    (show σ (phase.symm (q t).1.1.1) ≠ 0 by simpa only [he] using hσ0)
  convert hr using 1
  simp only [Pi.sub_apply,Function.comp_apply,he,hh,sub_self,zero_mul,sub_zero,pow_two]
  field_simp

/-- A neutral representative with zero phase component and height
equal to the scale gives derivative one for the actual height map
in the normalized chart. The outgoing phase shear cancels. -/
theorem physicalNormalizedHeight_unit_transport
    {phase : ℝ ≃ₜ ℝ} {K U V : ℝ→PhysicalSheetInput} {T : PhysicalSheetInput→PhysicalSheetInput}
    {θ α b : ℝ} (hT : DifferentiableAt ℝ T (K θ)) (hK : T (K θ)=K (θ+α))
    (hQ : fderiv ℝ T (K θ) (V θ) = V (θ+α)+b • U (θ+α))
    (hphase : ∀ t, (K t).1.1.1 = phase t)
    (hU : HasDerivAt K (U (θ+α)) (θ+α))
    (hU0 : (U (θ+α)).1.1.1 ≠ 0)
    (hV0 : (V (θ+α)).1.1.1 = 0)
    (hheight : DifferentiableAt ℝ (fun t => (V t).1.1.2) (θ+α))
    (hheight0 : (V (θ+α)).1.1.2 ≠ 0) :
    HasDerivAt
      (fun y : ℝ => physicalNormalizedHeight phase (fun t => (K t).1.1.2)
        (fun t => (V t).1.1.2) (T (K θ+y • V θ))) 1 0 := by
  let u := U (θ+α)
  let v := V (θ+α)
  let P := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let R := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let F := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (R.comp P)
  let G := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (R.comp P)
  have hF : HasDerivAt phase u.1.1.1 (θ+α) := by
    have hf := F.hasFDerivAt.comp_hasDerivAt (θ+α) hU
    have he : (⇑F ∘ K) = phase := funext hphase
    rw [he] at hf
    exact hf
  have hG : HasDerivAt (fun t => (K t).1.1.2) u.1.1.2 (θ+α) :=
    G.hasFDerivAt.comp_hasDerivAt (θ+α) hU
  have hray : HasDerivAt (fun y : ℝ => K θ+y • V θ) (V θ) 0 := by
    let M := ContinuousLinearMap.toSpanSingleton ℝ (V θ)
    have h : HasFDerivAt (⇑M) M 0 := M.hasFDerivAt
    have hh := h.hasDerivAt.const_add (K θ)
    change HasDerivAt (fun y : ℝ => K θ+y • V θ) ((1:ℝ) • V θ) 0 at hh
    simpa only [one_smul] using hh
  have hTa : HasFDerivAt T (fderiv ℝ T (K θ)) (K θ+(0:ℝ) • V θ) := by
    simpa only [zero_smul,add_zero] using hT.hasFDerivAt
  have hout := hTa.comp_hasDerivAt 0 hray
  simp only [hQ,Function.comp_def] at hout
  have e : T (K θ+(0:ℝ) • V θ)=K (θ+α) := by simpa only [zero_smul,add_zero] using hK
  have h := physicalNormalizedHeight_hasDerivAt hF hU0 hG hheight hheight0 hout
    (by rw [e,hphase]) (by rw [e])
  change HasDerivAt _ (((v.1.1.2+b*u.1.1.2)-u.1.1.2*(u.1.1.1⁻¹*
    (v.1.1.1+b*u.1.1.1)))/v.1.1.2) 0 at h
  have he : ((v.1.1.2+b*u.1.1.2)-u.1.1.2*(u.1.1.1⁻¹*(v.1.1.1+b*u.1.1.1)))/v.1.1.2=1 := by
    change v.1.1.1=0 at hV0
    rw [hV0,zero_add]
    have hh : u.1.1.1⁻¹*(b*u.1.1.1)=b := by
      calc
        _ = b*(u.1.1.1⁻¹*u.1.1.1) := by ring
        _ = b := by rw [inv_mul_cancel₀ hU0,mul_one]
    rw [hh,show v.1.1.2+b*u.1.1.2-u.1.1.2*b=v.1.1.2 by ring,div_self hheight0]
  rwa [he] at h

#print axioms physicalNormalizedHeight_hasDerivAt
#print axioms physicalNormalizedHeight_unit_transport

end
end BasinCrisis
