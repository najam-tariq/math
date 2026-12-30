import NT.DynamicalSystems.BasinCrisis.NewtonKernelRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonTopCohomologyTrace
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 150000

theorem newton_free_output_of_affine_rows {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s) (p q : NewtonDirections (NewtonAnalytic s))
    (h : ∀ a : ℂ, B.NewtonTopRows F C (p+a • q)) :
    newtonTopOutput B F C q = 0 := by
  have h₁ := newtonTopOutput_of_rows (h 1)
  have h₀ := newtonTopOutput_of_rows (h 0)
  rw [one_smul] at h₁
  rw [zero_smul,add_zero] at h₀
  have he : p+q-p=q := by abel
  rw [← he,newtonTopOutput_sub,h₁,h₀,sub_self]

set_option maxHeartbeats 1350000 in
/-- The actual top solve's normalized response trace supplies kernel
data on the direction strip. Both pivots are transported by their
means; neither needs to be tested again on that smaller strip. -/
def kernel_data_of_top_trace
    {R V T α : ℝ} {hT : 0 < T}
    (hVR : V ≤ R) (hTV : T ≤ V)
    (B : CoupledNewtonData (NewtonAnalytic R)) (Λ x0 xm xv : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxM : newtonFast α Λ xm = -B.fm) (hxV : newtonFast α Λ xv = -B.fv)
    (hp₁ : newtonMean (hT.trans_le (hTV.trans hVR)) (B.slowColumnM xm) ≠ 0)
    (F : NewtonTopCohomologyTrace (α:=α) (B.map (newtonRestrict hVR))
      (mapSlow (newtonRestrict hVR)
        (B.reduceSlow (newtonMean (hT.trans_le (hTV.trans hVR))) x0 xm xv)) hT hTV)
    (hp₂ : newtonMean (hT.trans_le hTV) (((B.map (newtonRestrict hVR)).tangentColumn
        (mapSlow (newtonRestrict hVR)
          (B.reduceSlow (newtonMean (hT.trans_le (hTV.trans hVR))) x0 xm xv)) F.yv)) ≠ 0)
    (hTop : ∀ q : ℂ, (B.map (newtonRestrict (hTV.trans hVR))).NewtonTopRows
      (newtonFast α (newtonRestrict (hTV.trans hVR) Λ)) (newtonCohomology T α) (F.particular+q • F.free)) :
    NewtonNormalizedKernelData (α:=α) hT (B.map (newtonRestrict (hTV.trans hVR)))
      (newtonRestrict (hTV.trans hVR) Λ) := by
  let r := newtonRestrict hVR
  let v := newtonRestrict hTV
  let q := newtonRestrict (hTV.trans hVR)
  let mR := newtonMean (hT.trans_le (hTV.trans hVR))
  let mV := newtonMean (hT.trans_le hTV)
  let mT := newtonMean hT
  let S := B.reduceSlow mR x0 xm xv
  have hm : ∀ x, mT (q x) = mR x := fun x => newtonRestrict_mean _ _ _ _
  have hS := map_slow_reduction q B mR mT hm x0 xm xv
  have hC : (B.map q).slowColumnM (q xm) = q (B.slowColumnM xm) := by
    simp [CoupledNewtonData.map,slowColumnM]
  have hComp (x : NewtonAnalytic R) : v (r x) = q x := newtonRestrict_comp_apply hVR hTV x
  have hTcol : (B.map q).tangentColumn (mapSlow q S) (v F.yv) =
      v ((B.map r).tangentColumn (mapSlow r S) F.yv) := by
    simp only [tangentColumn,CoupledNewtonData.map,mapSlow,map_add,map_mul,map_smul,hComp]
  refine ⟨fun z => hΛ (stripInclusion (hTV.trans hVR) z),q x0,q xm,q xv,v F.yv,
    ?_,?_,?_,?_,?_,?_,F.free,?_,?_,?_⟩
  · change newtonFast α (q Λ) (q xm) = -(q B.fm)
    rw [← newtonRestrict_fast,hxM,map_neg]
  · change newtonFast α (q Λ) (q xv) = -(q B.fv)
    rw [← newtonRestrict_fast,hxV,map_neg]
  · rw [hC,hm]
    exact hp₁
  · change mT (v F.yv) = 0
    rw [newtonRestrict_mean hTV hT (hT.trans_le hTV),F.yvMean]
  · change newtonCohomology T α (v F.yv) = ((B.map q).reduceSlow mT (q x0) (q xm) (q xv)).slowv
    rw [← newtonRestrict_cohomology,F.yvEq,hS]
    exact hComp S.slowv
  · change mT ((B.map q).tangentColumn ((B.map q).reduceSlow mT (q x0) (q xm) (q xv)) (v F.yv)) ≠ 0
    rw [hS,hTcol,newtonRestrict_mean hTV hT (hT.trans_le hTV)]
    exact hp₂
  · exact newton_free_output_of_affine_rows _ _ _ F.particular F.free hTop
  · change mT (F.tangent.vq • v F.yv+1) = 1
    rw [map_add,map_smul,newtonRestrict_mean hTV hT (hT.trans_le hTV),F.yvMean,smul_zero,zero_add]
    exact newtonMean_one hT
  · exact F.tqMean

#print axioms newton_free_output_of_affine_rows
#print axioms kernel_data_of_top_trace

end
end CoupledNewtonData
end BasinCrisis
