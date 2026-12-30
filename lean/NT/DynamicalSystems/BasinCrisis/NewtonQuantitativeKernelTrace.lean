import NT.DynamicalSystems.BasinCrisis.NewtonKernelFromTopTrace
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralTopSolve

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Keep the lower bounds, and not just nonvanishing, when the
normalized top trace is transported to the direction strip. -/
structure NewtonQuantitativeKernel {T H α K : ℝ} (hT : 0 < T)
    (B : CoupledNewtonData (NewtonAnalytic T)) (Λ : NewtonAnalytic T)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H) (hH : 0 < H) where
  kernel : NewtonNormalizedKernelData (α:=α) hT B Λ
  slow : K⁻¹ ≤ ‖newtonMean hT (B.slowColumnM kernel.xm)‖
  tangent : K⁻¹ ≤ ‖newtonMean hT (B.tangentColumn
    (B.reduceSlow (newtonMean hT) kernel.x0 kernel.xm kernel.xv) kernel.yv)‖
  height : K⁻¹ ≤ ‖newtonMean hH (J kernel.free)‖

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2500 in
/-- The two top means survive restriction and the height mean uses
the exact normalized free direction of the original trace. -/
def quantitative_kernel_of_top_trace
    {R V T H α K : ℝ} {hT : 0 < T}
    (hVR : V ≤ R) (hTV : T ≤ V) (hH : 0 < H) (hK : 0 < K)
    (B : CoupledNewtonData (NewtonAnalytic R)) (Λ x0 xm xv : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxM : newtonFast α Λ xm = -B.fm) (hxV : newtonFast α Λ xv = -B.fv)
    (hp₁ : K⁻¹ ≤ ‖newtonMean (hT.trans_le (hTV.trans hVR)) (B.slowColumnM xm)‖)
    (F : NewtonTopCohomologyTrace (α:=α) (B.map (newtonRestrict hVR))
      (mapSlow (newtonRestrict hVR)
        (B.reduceSlow (newtonMean (hT.trans_le (hTV.trans hVR))) x0 xm xv)) hT hTV)
    (hp₂ : K⁻¹ ≤ ‖newtonMean (hT.trans_le hTV) (((B.map (newtonRestrict hVR)).tangentColumn
        (mapSlow (newtonRestrict hVR)
          (B.reduceSlow (newtonMean (hT.trans_le (hTV.trans hVR))) x0 xm xv)) F.yv))‖)
    (hTop : ∀ q : ℂ, (B.map (newtonRestrict (hTV.trans hVR))).NewtonTopRows
      (newtonFast α (newtonRestrict (hTV.trans hVR) Λ)) (newtonCohomology T α) (F.particular+q • F.free))
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hp₃ : K⁻¹ ≤ ‖newtonMean hH (J F.free)‖) :
    NewtonQuantitativeKernel (α:=α) (K:=K) hT (B.map (newtonRestrict (hTV.trans hVR)))
      (newtonRestrict (hTV.trans hVR) Λ) J hH := by
  let r := newtonRestrict hVR
  let v := newtonRestrict hTV
  let q := newtonRestrict (hTV.trans hVR)
  let mR := newtonMean (hT.trans_le (hTV.trans hVR))
  let mV := newtonMean (hT.trans_le hTV)
  let mT := newtonMean hT
  let S := B.reduceSlow mR x0 xm xv
  have hn₁ := norm_pos_iff.mp ((inv_pos.mpr hK).trans_le hp₁)
  have hn₂ := norm_pos_iff.mp ((inv_pos.mpr hK).trans_le hp₂)
  let W := kernel_data_of_top_trace hVR hTV B Λ x0 xm xv hΛ hxM hxV hn₁ F hn₂ hTop
  have hm : ∀ x, mT (q x) = mR x := fun x => newtonRestrict_mean _ _ _ _
  have hS := map_slow_reduction q B mR mT hm x0 xm xv
  have hC : (B.map q).slowColumnM (q xm) = q (B.slowColumnM xm) := by
    simp [CoupledNewtonData.map,slowColumnM]
  have hComp (x : NewtonAnalytic R) : v (r x) = q x := newtonRestrict_comp_apply hVR hTV x
  have hTcol : (B.map q).tangentColumn (mapSlow q S) (v F.yv) =
      v ((B.map r).tangentColumn (mapSlow r S) F.yv) := by
    simp only [tangentColumn,CoupledNewtonData.map,mapSlow,map_add,map_mul,map_smul,hComp]
  refine ⟨W,?_,?_,hp₃⟩
  · change K⁻¹ ≤ ‖mT ((B.map q).slowColumnM (q xm))‖
    rw [hC,hm]
    exact hp₁
  · change K⁻¹ ≤ ‖mT ((B.map q).tangentColumn ((B.map q).reduceSlow mT (q x0) (q xm) (q xv)) (v F.yv))‖
    rw [hS,hTcol,newtonRestrict_mean hTV hT (hT.trans_le hTV)]
    exact hp₂

#print axioms quantitative_kernel_of_top_trace

end
end CoupledNewtonData
end BasinCrisis
