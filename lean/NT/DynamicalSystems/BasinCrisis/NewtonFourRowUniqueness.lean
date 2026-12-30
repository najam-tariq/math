import NT.DynamicalSystems.BasinCrisis.NewtonTopRowKernel
import NT.DynamicalSystems.BasinCrisis.NewtonFreeDirectionOverlap

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 140000

/-- Data of the two actual top pivots, with the mean-one homogeneous
slow direction used by the third pivot. -/
structure NewtonNormalizedKernelData {s α : ℝ} (hs : 0 < s)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ : NewtonAnalytic s) where
  expanding : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖
  x0 : NewtonAnalytic s
  xm : NewtonAnalytic s
  xv : NewtonAnalytic s
  yv : NewtonAnalytic s
  fastM : newtonFast α Λ xm = -B.fm
  fastV : newtonFast α Λ xv = -B.fv
  pivotSlow : newtonMean hs (B.slowColumnM xm) ≠ 0
  slowMean : newtonMean hs yv = 0
  slowEq : newtonCohomology s α yv = (B.reduceSlow (newtonMean hs) x0 xm xv).slowv
  pivotTangent : newtonMean hs (B.tangentColumn (B.reduceSlow (newtonMean hs) x0 xm xv) yv) ≠ 0
  free : NewtonDirections (NewtonAnalytic s)
  freeRows : newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) free = 0
  freeSlowMean : newtonMean hs free.2.1 = 1
  freeTangentMean : newtonMean hs free.2.2.1 = 0

theorem NewtonNormalizedKernelData.factor_homogeneous
    {s α γ τ : ℝ} {hs : 0 < s} {B : CoupledNewtonData (NewtonAnalytic s)} {Λ : NewtonAnalytic s}
    (W : NewtonNormalizedKernelData (α:=α) hs B Λ)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (p : NewtonDirections (NewtonAnalytic s))
    (hp : newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) p = 0)
    (hpt : newtonMean hs p.2.2.1 = 0) :
    p = newtonMean hs p.2.1 • W.free := by
  let a := newtonMean hs p.2.1
  apply sub_eq_zero.mp
  apply newton_top_normalized_kernel hs hγ hα B Λ W.xm W.xv W.yv W.x0 W.expanding W.fastM W.fastV
    W.pivotSlow W.slowMean W.slowEq W.pivotTangent
  · rw [newtonTopOutput_sub,newtonTopOutput_smul,hp,W.freeRows,smul_zero,sub_self]
  · change newtonMean hs (p.2.1-a • W.free.2.1) = 0
    rw [map_sub,map_smul,W.freeSlowMean,smul_eq_mul,mul_one]
    exact sub_self _
  · change newtonMean hs (p.2.2.1-a • W.free.2.2.1) = 0
    rw [map_sub,map_smul,W.freeTangentMean,hpt,smul_zero,sub_self]

/-- Take the mean of an exact fourth row on its solved width.
The rotation cohomology term vanishes before moving the mean back
to the response width. -/
theorem newton_scale_output_mean
    {s H U α : ℝ} (hU : 0 < U) (hUH : U ≤ H)
    (J : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (p : NewtonDirections (NewtonAnalytic s)) (η : NewtonAnalytic U) (g : NewtonAnalytic H)
    (hrow : newtonCohomology U α η+newtonRestrict hUH (J p) = newtonRestrict hUH g) :
    newtonMean (hU.trans_le hUH) (J p) = newtonMean (hU.trans_le hUH) g := by
  have h := congrArg (fun u => newtonMean hU u) hrow
  have hzero : newtonMean hU (newtonCohomology U α η) = 0 :=
    stripMean_cohomology (α:=α) hU η.property.2
  simpa only [map_add,hzero,zero_add,newtonRestrict_mean hUH hU (hU.trans_le hUH)] using h

/-- The actual four-row solve is unique with its tangent and scale
means normalized. Solutions expressed in different ways therefore
agree if they solve the same rows. -/
theorem newton_four_rows_normalized_unique
    {s H U α γ τ : ℝ} {hs : 0 < s} {B : CoupledNewtonData (NewtonAnalytic s)} {Λ : NewtonAnalytic s}
    (W : NewtonNormalizedKernelData (α:=α) hs B Λ)
    (hU : 0 < U) (hUH : U ≤ H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (J : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (hThird : newtonMean (hU.trans_le hUH) (J W.free) ≠ 0)
    {p q : NewtonDirections (NewtonAnalytic s)} {η ζ : NewtonAnalytic U}
    (hTop : newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) p =
      newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) q)
    (hpt : newtonMean hs p.2.2.1 = newtonMean hs q.2.2.1)
    (hη : newtonMean hU η = newtonMean hU ζ)
    (hScale : newtonCohomology U α η+newtonRestrict hUH (J p) =
      newtonCohomology U α ζ+newtonRestrict hUH (J q)) :
    p = q ∧ η = ζ := by
  have hTop₀ : newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) (p-q) = 0 := by
    rw [newtonTopOutput_sub,hTop,sub_self]
  have ht₀ : newtonMean hs (p-q).2.2.1 = 0 := by
    change newtonMean hs (p.2.2.1-q.2.2.1) = 0
    rw [map_sub,hpt,sub_self]
  have he := W.factor_homogeneous hγ hα (p-q) hTop₀ ht₀
  have hMean : newtonMean (hU.trans_le hUH) (J (p-q)) = 0 := by
    have h := congrArg (fun f => newtonMean hU f) hScale
    have h₀ (u : NewtonAnalytic U) : newtonMean hU (newtonCohomology U α u) = 0 :=
      stripMean_cohomology (α:=α) hU u.property.2
    simp only [map_add,h₀,zero_add,newtonRestrict_mean hUH hU (hU.trans_le hUH)] at h
    rw [map_sub,map_sub,h,sub_self]
  rw [he,map_smul,map_smul,smul_eq_mul] at hMean
  have hz := (mul_eq_zero.mp hMean).resolve_right hThird
  have hpq : p = q := sub_eq_zero.mp (by rw [he,hz,zero_smul])
  have hEq : newtonCohomology U α η = newtonCohomology U α ζ := by
    rw [hpq] at hScale
    exact add_right_cancel hScale
  exact ⟨hpq,newton_cohomology_normalized_unique hU hγ hα hEq hη⟩

#print axioms NewtonNormalizedKernelData.factor_homogeneous
#print axioms newton_four_rows_normalized_unique

end
end CoupledNewtonData
end BasinCrisis
