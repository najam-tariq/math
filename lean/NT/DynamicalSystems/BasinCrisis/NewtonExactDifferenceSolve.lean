import NT.DynamicalSystems.BasinCrisis.NewtonBoundedSolveFromKernel
import NT.DynamicalSystems.BasinCrisis.NewtonTopDifferenceForcing
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Coordinatewise restriction of the actual vector direction is
transitive. -/
theorem newtonDirectionRestrict_comp_apply {R T s : ℝ} (hT : T ≤ R) (hs : s ≤ T)
    (p : NewtonDirections (NewtonAnalytic R)) :
    newtonDirectionRestrict hs (newtonDirectionRestrict hT p) =
      newtonDirectionRestrict (hs.trans hT) p := by
  simp only [newtonDirectionRestrict,newtonRestrict_comp_apply]

set_option maxHeartbeats 2250000 in
set_option maxRecDepth 3000 in
/-- A bounded solve of the exact mixed forcing on the refined
widths, transferred to the restriction of the witnessed correction
difference. The coefficients of the new side and its three pivot
means are unchanged. -/
theorem newton_exact_difference_solve_budget
    {T H U R S t h u α β γ τ K E : ℝ}
    {hT : 0 < T} {B C : CoupledNewtonData (NewtonAnalytic T)} {Λ M : NewtonAnalytic T}
    (W : NewtonNormalizedKernelData (α:=α) hT B Λ)
    (hR : R < T) (hSR : S < R) (htS : t < S) (ht : 0 < t)
    (hUH : U ≤ H) (hhU : h < U) (huh : u < h) (hu : 0 < u)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hGap₁ : R-S ≤ 1) (hGap₂ : S-t ≤ 1) (hGap₃ : h-u ≤ 1)
    (hLoss₁ : newtonGapCost R S n γ ≤ K) (hLoss₂ : newtonGapCost S t n γ ≤ K)
    (hLoss₃ : newtonGapCost h u n γ ≤ K)
    (hB : NewtonColumnsBound B K)
    (hp₁ : K⁻¹ ≤ ‖newtonMean hT (B.slowColumnM W.xm)‖)
    (hp₂ : K⁻¹ ≤ ‖newtonMean hT (B.tangentColumn (B.reduceSlow (newtonMean hT) W.x0 W.xm W.xv) W.yv)‖)
    (J L : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (J' : NewtonDirections (NewtonAnalytic t) →ₗ[ℂ] NewtonAnalytic h)
    (hJ' : ∀ p, J' (newtonDirectionRestrict ((htS.trans hSR).trans hR).le p) =
      newtonRestrict (hhU.le.trans hUH) (J p))
    (hJ : ∀ p, ‖(J' p).val‖ ≤ K*newtonDirectionSize p)
    (hp₃ : K⁻¹ ≤ ‖newtonMean ((hu.trans huh).trans_le (hhU.le.trans hUH)) (J W.free)‖)
    (g f : NewtonAnalytic H) (p q : NewtonDirections (NewtonAnalytic T)) (η ζ : NewtonAnalytic U)
    (hp : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p)
    (hq : C.NewtonTopRows (newtonFast β M) (newtonCohomology T β) q)
    (hpt : newtonMean hT p.2.2.1 = 0) (hqt : newtonMean hT q.2.2.1 = 0)
    (hη : newtonMean (hu.trans (huh.trans hhU)) η = 0)
    (hζ : newtonMean (hu.trans (huh.trans hhU)) ζ = 0)
    (hpRow : newtonCohomology U α η+newtonRestrict hUH (J p) = newtonRestrict hUH g)
    (hqRow : newtonCohomology U β ζ+newtonRestrict hUH (L q) = newtonRestrict hUH f)
    (hTop : NewtonResidualsBound (newtonTopDifferenceData (α:=α) (β:=β) hR.le B C Λ M q) E)
    (hHeight : ‖(newtonRestrict hhU.le (newtonHeightDifferenceAt α β J L g f q ζ hUH)).val‖ ≤ E) :
    newtonDirectionSize (newtonDirectionRestrict ((htS.trans hSR).trans hR).le (p-q)) ≤ K^46*E ∧
      ‖(newtonRestrict (huh.trans hhU).le (η-ζ)).val‖ ≤ K^48*E := by
  let hTR := (htS.trans hSR).le
  let htT := ((htS.trans hSR).trans hR).le
  let huU := (huh.trans hhU).le
  let hR₀ := hT
  let hR' := ht.trans (htS.trans hSR)
  let r := newtonRestrict hR.le
  let B₀ := B.map r
  let F := newtonTopDifferenceData (α:=α) (β:=β) hR.le B C Λ M q
  let G := newtonRestrict hhU.le (newtonHeightDifferenceAt α β J L g f q ζ hUH)
  let WR := W.restrict hR.le hR'
  let V : NewtonNormalizedKernelData (α:=α) hR' F (r Λ) := WR.replaceRhs F.fastRhs F.slowRhs F.tangentRhs
  have hB' : NewtonColumnsBound F K := by
    have hb := newtonColumnsBound_map hB hR.le
    exact ⟨hb.U,hb.T,hb.D,hb.fm,hb.fv,hb.sm,hb.sv,hb.tm,hb.tv⟩
  have hp₁' : K⁻¹ ≤ ‖newtonMean hR' (F.slowColumnM V.xm)‖ := by
    change K⁻¹ ≤ ‖newtonMean hR' ((B.map r).slowColumnM WR.xm)‖
    rw [W.pivotSlow_restrict]
    exact hp₁
  have hp₂' : K⁻¹ ≤ ‖newtonMean hR' (F.tangentColumn (F.reduceSlow (newtonMean hR') V.x0 V.xm V.xv) V.yv)‖ := by
    change K⁻¹ ≤ ‖newtonMean hR' ((B.map r).tangentColumn
      ((B.map r).reduceSlow (newtonMean hR') WR.x0 WR.xm WR.xv) WR.yv)‖
    rw [W.pivotTangent_restrict]
    exact hp₂
  have hp₃' : K⁻¹ ≤ ‖newtonMean (hu.trans huh) (J' (newtonDirectionRestrict hTR V.free))‖ := by
    change K⁻¹ ≤ ‖newtonMean (hu.trans huh)
      (J' (newtonDirectionRestrict hTR (newtonDirectionRestrict hR.le W.free)))‖
    rw [newtonDirectionRestrict_comp_apply,hJ',newtonRestrict_mean]
    exact hp₃
  have htop : (F.map (newtonRestrict hTR)).NewtonTopRows
      (newtonFast α (newtonRestrict hTR (r Λ))) (newtonCohomology t α)
        (newtonDirectionRestrict htT (p-q)) := by
    have he := newtonTopRows_restrict hTR (newton_top_difference_solves hR.le B C Λ M p q hp hq)
    rw [newtonDirectionRestrict_comp_apply] at he
    exact he
  have htmean : newtonMean ht (newtonDirectionRestrict htT (p-q)).2.2.1 = 0 := by
    change newtonMean ht (newtonRestrict htT (p.2.2.1-q.2.2.1)) = 0
    rw [newtonRestrict_mean htT ht hR₀,map_sub,hpt,hqt,sub_self]
  have humean : newtonMean hu (newtonRestrict huU (η-ζ)) = 0 := by
    rw [newtonRestrict_mean huU hu (hu.trans (huh.trans hhU)),map_sub,hη,hζ,sub_self]
  have hrow := newton_actual_height_difference_eq J L g f p q η ζ hUH hpRow hqRow
  have hr : newtonCohomology u α (newtonRestrict huU (η-ζ))+
      newtonRestrict huh.le (J' (newtonDirectionRestrict htT (p-q))) = newtonRestrict huh.le G := by
    rw [hJ',newtonRestrict_comp_apply,newtonRestrict_comp_apply,← newtonRestrict_cohomology]
    change newtonRestrict huU (newtonCohomology U α (η-ζ))+
      newtonRestrict (huU.trans hUH) (J (p-q)) =
        newtonRestrict huU (newtonHeightDifferenceAt α β J L g f q ζ hUH)
    rw [← newtonRestrict_comp_apply hUH huU,← map_add,hrow]
  exact newton_solve_with_retained_kernel_budget V ht htS hSR hu huh hγ hα hn hK hE
    hGap₁ hGap₂ hGap₃ hLoss₁ hLoss₂ hLoss₃ hB' hTop hp₁' hp₂' J' hJ G hHeight hp₃'
    (newtonDirectionRestrict htT (p-q)) (newtonRestrict huU (η-ζ)) htop htmean humean hr

#print axioms newton_exact_difference_solve_budget

end
end CoupledNewtonData
end BasinCrisis
