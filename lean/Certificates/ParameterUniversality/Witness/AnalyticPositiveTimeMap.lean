import Witness.AnalyticRealPrimitive
import Witness.PositiveVelocityFlow

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Analyticity is checked from equality of the primitive
derivative with the reciprocal on an open collar. -/
theorem PositiveVelocityFlow.primitive_analyticAt
    {w P : ℝ → ℝ} {lo hi : ℝ} {Φ : ℝ → ℝ → ℝ}
    (H : PositiveVelocityFlow w lo hi P Φ) {x : ℝ} (hx : x∈Icc lo hi)
    (hw : AnalyticAt ℝ w x) :
    AnalyticAt ℝ P x := by
  have hxw : 0 < w x := inv_pos.mp ((H.primitive_deriv_on x hx) ▸ H.primitive_deriv_pos x)
  obtain ⟨ε,hε,hEq⟩ := H.primitive_deriv_near
  have hx' : x∈Ioo (lo-ε) (hi+ε) := ⟨by linarith only [hx.1,hε],by linarith only [hx.2,hε]⟩
  have hNear : (fun y => (w y)⁻¹) =ᶠ[𝓝 x] deriv P :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx') fun y hy => (hEq (Ioo_subset_Icc_self hy)).symm
  exact analyticAt_of_analyticAt_deriv (H.primitive_smooth.differentiable (by simp [shapeSmoothOrder]))
    ((hw.inv hxw.ne').congr hNear)

/-- The reciprocal relation also gives the exact second
derivative of the translation coordinate. -/
theorem PositiveVelocityFlow.primitive_second_deriv
    {w P : ℝ → ℝ} {lo hi : ℝ} {Φ : ℝ → ℝ → ℝ}
    (H : PositiveVelocityFlow w lo hi P Φ) {x : ℝ} (hx : x∈Icc lo hi)
    (hw : DifferentiableAt ℝ w x) :
    deriv (deriv P) x = -deriv w x / (w x)^2 := by
  have hxw : 0 < w x := inv_pos.mp ((H.primitive_deriv_on x hx) ▸ H.primitive_deriv_pos x)
  obtain ⟨ε,hε,hEq⟩ := H.primitive_deriv_near
  have hx' : x∈Ioo (lo-ε) (hi+ε) := ⟨by linarith only [hx.1,hε],by linarith only [hx.2,hε]⟩
  have hNear : deriv P =ᶠ[𝓝 x] (fun y => (w y)⁻¹) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx') fun y hy => hEq (Ioo_subset_Icc_self hy)
  rw [hNear.deriv_eq]
  exact (hw.hasDerivAt.inv hxw.ne').deriv

/-- The actual time map is jointly analytic near zero time
at every point where the old positive velocity is analytic. -/
theorem PositiveVelocityFlow.analyticAt_time_zero
    {w P : ℝ → ℝ} {lo hi : ℝ} {Φ : ℝ → ℝ → ℝ}
    (H : PositiveVelocityFlow w lo hi P Φ) {x : ℝ} (hx : x∈Icc lo hi)
    (hw : AnalyticAt ℝ w x) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => Φ z.1 z.2) (0,x) := by
  let Q := invFun P
  have hQ : LeftInverse Q P := leftInverse_invFun H.primitive_mono.injective
  have hP := H.primitive_analyticAt hx hw
  have hQa : AnalyticAt ℝ Q (P x) :=
    (contDiffAt_invFun_of_deriv_ne (n:=⊤) H.primitive_mono.injective hP.contDiffAt
      (by simp) (H.primitive_deriv_pos x).ne').analyticAt
  have hArg : AnalyticAt ℝ (fun z : ℝ×ℝ => P z.2+z.1) (0,x) :=
    (hP.comp analyticAt_snd).add analyticAt_fst
  have hVal : (fun z : ℝ×ℝ => P z.2+z.1) (0,x) = P x := add_zero _
  have hCom := hQa.comp_of_eq' hArg hVal
  have hEq : (fun z : ℝ×ℝ => Q (P z.2+z.1)) = (fun z : ℝ×ℝ => Φ z.1 z.2) :=
    funext fun z => (H.translates z.1 z.2) ▸ hQ (Φ z.1 z.2)
  rwa [hEq] at hCom

#print axioms PositiveVelocityFlow.primitive_analyticAt
#print axioms PositiveVelocityFlow.primitive_second_deriv
#print axioms PositiveVelocityFlow.analyticAt_time_zero

end
end FeigenbaumTangency
