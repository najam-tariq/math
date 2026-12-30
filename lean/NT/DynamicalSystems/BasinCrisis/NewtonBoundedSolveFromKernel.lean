import NT.DynamicalSystems.BasinCrisis.NewtonKernelFromTopTrace
import NT.DynamicalSystems.BasinCrisis.NewtonActualSolveBudgetTransfer
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonQuantified

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 170000

private theorem fast_response_eq_of_same_forcing {s α : ℝ} {Λ u v : NewtonAnalytic s}
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hEq : newtonFast α Λ u = newtonFast α Λ v) : u = v := by
  have he : newtonFast α Λ (u-v) = 0 := by rw [map_sub,hEq,sub_self]
  have h0 := newtonFast_solution_bound hΛ he
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact norm_le_zero_iff.mp (by simpa using h0)

set_option maxHeartbeats 1450000 in
/-- Solve the inhomogeneous top system on the prescribed work
widths, keeping the transported free direction from the supplied
kernel data. The same pivot bounds govern the new forcing. -/
theorem NewtonNormalizedKernelData.bounded_top_of_quantitative_pivots
    {R S T α γ τ K E : ℝ} {hR : 0 < R} {B : CoupledNewtonData (NewtonAnalytic R)}
    {Λ : NewtonAnalytic R} (W : NewtonNormalizedKernelData (α:=α) hR B Λ)
    (hT : 0 < T) (hTS : T < S) (hSR : S < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hGap₁ : R-S ≤ 1) (hGap₂ : S-T ≤ 1)
    (hLoss₁ : newtonGapCost R S n γ ≤ K) (hLoss₂ : newtonGapCost S T n γ ≤ K)
    (hB : NewtonColumnsBound B K) (hE₀ : NewtonResidualsBound B E)
    (hp₁ : K⁻¹ ≤ ‖newtonMean hR (B.slowColumnM W.xm)‖)
    (hp₂ : K⁻¹ ≤ ‖newtonMean hR (B.tangentColumn (B.reduceSlow (newtonMean hR) W.x0 W.xm W.xv) W.yv)‖) :
    let q := newtonRestrict (hTS.trans hSR).le
    let WT := W.restrict (hTS.trans hSR).le hT
    ∃ p0 : NewtonDirections (NewtonAnalytic T),
      (∀ a : ℂ, (B.map q).NewtonTopRows (newtonFast α (q Λ)) (newtonCohomology T α) (p0+a • WT.free)) ∧
      newtonMean hT p0.2.2.1 = 0 ∧ newtonDirectionSize p0 ≤ K^26*E ∧ newtonDirectionSize WT.free ≤ K^16 := by
  let r := newtonRestrict hSR.le
  let v := newtonRestrict hTS.le
  let q := newtonRestrict (hTS.trans hSR).le
  let hS := hT.trans hTS
  let M := newtonMean hS
  let N := newtonMean hR
  let WT := W.restrict (hTS.trans hSR).le hT
  let S₀ := B.reduceSlow N W.x0 W.xm W.xv
  have fM (xm : NewtonAnalytic R) (he : newtonFast α Λ xm = -B.fm) : xm = W.xm :=
    fast_response_eq_of_same_forcing W.expanding (he.trans W.fastM.symm)
  have fV (xv : NewtonAnalytic R) (he : newtonFast α Λ xv = -B.fv) : xv = W.xv :=
    fast_response_eq_of_same_forcing W.expanding (he.trans W.fastV.symm)
  have hslow (x : NewtonAnalytic R) (he : newtonFast α Λ x = -B.fm) :
      K⁻¹ ≤ ‖N (B.slowColumnM x)‖ := by
    rw [fM x he]
    exact hp₁
  have htan (x0 xm xv : NewtonAnalytic R) (_ : newtonFast α Λ x0 = B.fastRhs)
      (hxm : newtonFast α Λ xm = -B.fm) (hxv : newtonFast α Λ xv = -B.fv)
      (yv : NewtonAnalytic S) (hym : M yv = 0)
      (hye : newtonCohomology S α yv = r (B.reduceSlow N x0 xm xv).slowv)
      (_ : ‖yv.val‖ ≤ newtonGapCost R S n γ*‖(B.reduceSlow N x0 xm xv).slowv.val‖) :
      K⁻¹ ≤ ‖M ((B.map r).tangentColumn (mapSlow r (B.reduceSlow N x0 xm xv)) yv)‖ := by
    rw [fM xm hxm,fV xv hxv] at hye ⊢
    have hy : yv = r W.yv := by
      apply newton_cohomology_normalized_unique hS hγ hα
      · rw [hye,← newtonRestrict_cohomology,W.slowEq]
        rfl
      · rw [hym,newtonRestrict_mean hSR.le hS hR,W.slowMean]
    rw [hy]
    have he : (B.map r).tangentColumn (mapSlow r (B.reduceSlow N x0 W.xm W.xv)) (r W.yv) =
        r (B.tangentColumn S₀ W.yv) := by
      change (B.map r).tangentColumn (mapSlow r S₀) (r W.yv) = _
      simp [tangentColumn,CoupledNewtonData.map,mapSlow]
    rw [he,newtonRestrict_mean hSR.le hS hR]
    exact hp₂
  obtain ⟨p0,pq,htop,_,hmq,h0t,htq,hp0,hpq,_⟩ := analytic_coupled_newton_top_budget_witness hT hTS hSR
    hγ hα hn hK hE hGap₁ hGap₂ hLoss₁ hLoss₂ B Λ W.expanding hB hE₀ hslow htan
  -- The Duhamel choice on the smaller strip does not change the
  -- normalized homogeneous response already fixed by the pivots.
  have htop' (a : ℂ) : (B.map q).NewtonTopRows (newtonFast α (q Λ)) (newtonCohomology T α)
      (p0+a • pq) := htop a
  have hf := newton_free_output_of_affine_rows (B.map q) (newtonFast α (q Λ))
    (newtonCohomology T α) p0 pq htop'
  have eq := WT.factor_homogeneous hγ hα pq hf htq
  rw [hmq,one_smul] at eq
  have hfBound : newtonDirectionSize WT.free ≤ K^16 := by
    rw [← eq]
    exact hpq
  refine ⟨p0,?_,h0t,hp0,hfBound⟩
  intro a
  rw [← eq]
  exact htop' a

/-- The bounded comparison solve transfers directly to an already
realized normalized correction. Both the top particular solution
and the scale solution are constructed on the comparison widths. -/
theorem newton_solve_with_retained_kernel_budget {R S T H U α γ τ K E : ℝ}
    {hR : 0 < R} {B : CoupledNewtonData (NewtonAnalytic R)} {Λ : NewtonAnalytic R}
    (W : NewtonNormalizedKernelData (α:=α) hR B Λ)
    (hT : 0 < T) (hTS : T < S) (hSR : S < R)
    (hU : 0 < U) (hUH : U < H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hGap₁ : R-S ≤ 1) (hGap₂ : S-T ≤ 1) (hGap₃ : H-U ≤ 1)
    (hLoss₁ : newtonGapCost R S n γ ≤ K) (hLoss₂ : newtonGapCost S T n γ ≤ K)
    (hLoss₃ : newtonGapCost H U n γ ≤ K)
    (hB : NewtonColumnsBound B K) (hE₀ : NewtonResidualsBound B E)
    (hp₁ : K⁻¹ ≤ ‖newtonMean hR (B.slowColumnM W.xm)‖)
    (hp₂ : K⁻¹ ≤ ‖newtonMean hR (B.tangentColumn (B.reduceSlow (newtonMean hR) W.x0 W.xm W.xv) W.yv)‖)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hJ : ∀ v, ‖(J v).val‖ ≤ K*newtonDirectionSize v)
    (g : NewtonAnalytic H) (hg : ‖g.val‖ ≤ E)
    (hp₃ : K⁻¹ ≤ ‖newtonMean (hU.trans hUH) (J (newtonDirectionRestrict (hTS.trans hSR).le W.free))‖)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (hTop : (B.map (newtonRestrict (hTS.trans hSR).le)).NewtonTopRows
      (newtonFast α (newtonRestrict (hTS.trans hSR).le Λ)) (newtonCohomology T α) p)
    (hpt : newtonMean hT p.2.2.1 = 0) (hη : newtonMean hU η = 0)
    (hRow : newtonCohomology U α η+newtonRestrict hUH.le (J p) = newtonRestrict hUH.le g) :
    newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E := by
  obtain ⟨p0,htop,h0t,hp0,hpq⟩ := W.bounded_top_of_quantitative_pivots hT hTS hSR hγ hα hn
    hK hE hGap₁ hGap₂ hLoss₁ hLoss₂ hB hE₀ hp₁ hp₂
  exact newton_actual_solve_budget_transfer (W.restrict (hTS.trans hSR).le hT) hU hUH hGap₃
    hγ hα hn hK hE hLoss₃ J hJ g hg hp₃ p0 htop hp0 hpq h0t p η hTop hpt hη hRow

#print axioms NewtonNormalizedKernelData.bounded_top_of_quantitative_pivots
#print axioms newton_solve_with_retained_kernel_budget

end
end CoupledNewtonData
end BasinCrisis
