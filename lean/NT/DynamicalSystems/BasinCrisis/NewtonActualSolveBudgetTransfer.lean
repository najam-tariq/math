import NT.DynamicalSystems.BasinCrisis.NewtonHeightDifferenceForcing
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonCorrectionBound

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 160000

/-- Every normalized solution of the same top data is its
particular solution plus the actual free response multiplied by
the mean of its slow coordinate. -/
theorem NewtonNormalizedKernelData.normalized_top_decomposition
    {s α γ τ : ℝ} {hs : 0 < s} {B : CoupledNewtonData (NewtonAnalytic s)} {Λ : NewtonAnalytic s}
    (W : NewtonNormalizedKernelData (α:=α) hs B Λ)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (p p0 : NewtonDirections (NewtonAnalytic s))
    (hp : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology s α) p)
    (h0 : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology s α) p0)
    (hpt : newtonMean hs p.2.2.1 = 0) (h0t : newtonMean hs p0.2.2.1 = 0)
    (h0y : newtonMean hs p0.2.1 = 0) :
    p = p0+newtonMean hs p.2.1 • W.free := by
  have he : newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) (p-p0) = 0 := by
    rw [newtonTopOutput_sub,newtonTopOutput_of_rows hp,newtonTopOutput_of_rows h0,sub_self]
  have ht : newtonMean hs (p-p0).2.2.1 = 0 := by
    change newtonMean hs (p.2.2.1-p0.2.2.1) = 0
    rw [map_sub,hpt,h0t,sub_self]
  have hy : newtonMean hs (p-p0).2.1 = newtonMean hs p.2.1 := by
    change newtonMean hs (p.2.1-p0.2.1) = _
    rw [map_sub,h0y,sub_zero]
  have h := W.factor_homogeneous hγ hα (p-p0) he ht
  rw [hy] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

set_option maxHeartbeats 1400000 in
/-- The existing shrinking-width norm estimates apply to the actual
normalized correction, independently of the particular solution
selected when deriving those estimates. -/
theorem newton_actual_solve_budget_transfer {T H U α γ τ K E : ℝ}
    {hT : 0 < T} {B : CoupledNewtonData (NewtonAnalytic T)} {Λ : NewtonAnalytic T}
    (W : NewtonNormalizedKernelData (α:=α) hT B Λ)
    (hU : 0 < U) (hUH : U < H) (hGap : H-U ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hLoss : newtonGapCost H U n γ ≤ K)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hJ : ∀ v, ‖(J v).val‖ ≤ K*newtonDirectionSize v)
    (g : NewtonAnalytic H) (hg : ‖g.val‖ ≤ E) (hPivot : K⁻¹ ≤ ‖newtonMean (hU.trans hUH) (J W.free)‖)
    (p0 : NewtonDirections (NewtonAnalytic T))
    (htop : ∀ q : ℂ, B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) (p0+q • W.free))
    (hp0 : newtonDirectionSize p0 ≤ K^26*E) (hpq : newtonDirectionSize W.free ≤ K^16)
    (h0t : newtonMean hT p0.2.2.1 = 0)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (hp : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p)
    (hpt : newtonMean hT p.2.2.1 = 0) (hη : newtonMean hU η = 0)
    (hrow : newtonCohomology U α η+newtonRestrict hUH.le (J p) = newtonRestrict hUH.le g) :
    newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E := by
  obtain ⟨q,v,hq,hm,hs,_,hb,hv⟩ := analytic_coupled_newton_finish_budget
    hU hUH hGap hγ hα hn hK hE hLoss B Λ p0 W.free htop hp0 hpq J hJ g hg hPivot
  have hqt : newtonMean hT (p0+q • W.free).2.2.1 = 0 := by
    change newtonMean hT (p0.2.2.1+q • W.free.2.2.1) = 0
    rw [map_add,map_smul,h0t,W.freeTangentMean,smul_zero,add_zero]
  have hThird : newtonMean (hU.trans_le hUH.le) (J W.free) ≠ 0 := by
    exact norm_pos_iff.mp ((inv_pos.mpr (by linarith : 0 < K)).trans_le hPivot)
  have ⟨he,hv'⟩ := newton_four_rows_normalized_unique W hU hUH.le hγ hα J hThird
    ((newtonTopOutput_of_rows hp).trans (newtonTopOutput_of_rows hq).symm)
    (hpt.trans hqt.symm) (hη.trans hm.symm) (hrow.trans hs.symm)
  exact ⟨he ▸ hb,hv' ▸ hv⟩

#print axioms NewtonNormalizedKernelData.normalized_top_decomposition
#print axioms newton_actual_solve_budget_transfer

end
end CoupledNewtonData
end BasinCrisis
