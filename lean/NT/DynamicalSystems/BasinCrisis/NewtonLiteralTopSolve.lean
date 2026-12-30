import NT.DynamicalSystems.BasinCrisis.NewtonLiteralLinearInputs
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonQuantified

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The common coefficient tests for the first two pivots. The
Cauchy cost in the tangent test is from a fixed comparison strip. -/
structure NewtonFirstTwoPivotTests (s V ε ρ γ : ℝ) (n : ℕ) : Prop where
  coeff : (6+4*ε)*ρ ≤ 1
  slow : 4*((6+4*ε)*ρ) ≤ ε
  tangent : fixedTangentPivotCost ε (newtonGapCost s V n γ)*((6+4*ε)*ρ) ≤ 1/2

/-- Three active work widths used for solving the top rows from the
old sampled strip. -/
structure NewtonTopSolveWidths (s M T : ℝ) : Prop where
  pos : 0 < T
  active : T < M
  source : M < s
  gap₁ : s-M ≤ 1
  gap₂ : M-T ≤ 1

theorem NewtonTopSolveWidths.to_source {s M T : ℝ}
    (W : NewtonTopSolveWidths s M T) : T < s := W.active.trans W.source

private theorem slow_pivot_of_tests {s α ε ρ V γ : ℝ} {n : ℕ}
    (hs : 0 < s) (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (B : CoupledNewtonData (NewtonAnalytic s)) (hB : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (Λ xm : NewtonAnalytic s) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxm : newtonFast α Λ xm = -B.fm)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n) :
    ε/2 ≤ ‖newtonMean hs (B.slowColumnM xm)‖ := by
  let c := (6+4*ε)*ρ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply analytic_slow_pivot_bound hs hε B Λ xm hΛ hxm
  have hf : (2/3)*‖B.fm.val‖ ≤ c := by
    have h := mul_le_mul_of_nonneg_right (by norm_num : (2/3:ℝ) ≤ 1) (norm_nonneg B.fm.val)
    rw [one_mul] at h
    exact h.trans hB.fm
  have hp : c*c ≤ c := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right tests.coeff hc
  have hm := (mul_le_mul hB.D hf (by positivity) hc).trans hp
  exact (add_le_add hB.sm hm).trans (by dsimp [c]; linarith [tests.slow])

set_option maxHeartbeats 1700000 in
/-- Solve and budget the three retained rows on their actual work
widths using the fixed first two pivot tests. Retain the normalized
active free solve so the third pivot can use the same direction. -/
theorem actual_top_solve_of_pivots
    {s M T V α ε ρ γ τ K E : ℝ} {n : ℕ}
    (W : NewtonTopSolveWidths s M T)
    (hV : 0 < V) (hVs : V < s) (hGap : s-V ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hKslow : K⁻¹ ≤ ε/2)
    (h₁ : newtonGapCost s M n γ ≤ K) (h₂ : newtonGapCost M T n γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hNear : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (hCoef : NewtonColumnsBound B K) (hRhs : NewtonResidualsBound B E)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n) :
    let φ := newtonRestrict W.to_source.le
    ∃ (p0 pq : NewtonDirections (NewtonAnalytic T)),
      (∀ q : ℂ, (B.map φ).NewtonTopRows (newtonFast α (φ Λ)) (newtonCohomology T α) (p0+q • pq)) ∧
      newtonDirectionSize p0 ≤ K^26*E ∧ newtonDirectionSize pq ≤ K^16 ∧
      ∃ x0 xm xv : NewtonAnalytic s, newtonFast α Λ x0 = B.fastRhs ∧
        newtonFast α Λ xm = -B.fm ∧ newtonFast α Λ xv = -B.fv ∧
        ∃ F : NewtonFreeOverlapSolution (α:=α) B
          (B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv)
          W.source.le W.active.le W.pos, pq = F.direction ∧
        ∃ H : NewtonTopCohomologyTrace (α:=α) (B.map (newtonRestrict W.source.le))
          (mapSlow (newtonRestrict W.source.le)
            (B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv)) W.pos W.active.le,
          p0 = H.particular ∧ pq = H.free := by
  have hslow (xm : NewtonAnalytic s) (hxm : newtonFast α Λ xm = -B.fm) :
      K⁻¹ ≤ ‖newtonMean (W.pos.trans W.to_source) (B.slowColumnM xm)‖ :=
    hKslow.trans (slow_pivot_of_tests (W.pos.trans W.to_source) hε hρ B hNear Λ xm hΛ hxm tests)
  have hKhalf : K⁻¹ ≤ 1/2 := by
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hK
    simpa only [one_div] using e
  have hc : 0 ≤ (6+4*ε)*ρ := by positivity
  have htan (x0 xm xv : NewtonAnalytic s)
      (_ : newtonFast α Λ x0 = B.fastRhs) (hm : newtonFast α Λ xm = -B.fm)
      (hv : newtonFast α Λ xv = -B.fv) (yv : NewtonAnalytic M)
      (hmean : newtonMean (W.pos.trans W.active) yv = 0)
      (heq : newtonCohomology M α yv = newtonRestrict W.source.le
        (B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv).slowv)
      (_ : ‖yv.val‖ ≤ newtonGapCost s M n γ*
        ‖(B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv).slowv.val‖) :
      K⁻¹ ≤ ‖newtonMean (W.pos.trans W.active)
        ((B.map (newtonRestrict W.source.le)).tangentColumn
          (mapSlow (newtonRestrict W.source.le)
            (B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv)) yv)‖ :=
    hKhalf.trans (tangent_pivot_from_overlap (W.pos.trans W.active) hV W.source.le hVs hGap
      hγ hα hn hε hc tests.coeff tests.slow B hNear Λ x0 xm xv hΛ hm hv tests.tangent yv hmean heq)
  obtain ⟨p0,pq,ht,_,_,_,_,h0,hq,hw⟩ := analytic_coupled_newton_top_budget_witness
    W.pos W.active W.source hγ hα hn hK hE W.gap₁ W.gap₂ h₁ h₂ B Λ hΛ hCoef hRhs hslow htan
  exact ⟨p0,pq,ht,h0,hq,hw⟩

#print axioms actual_top_solve_of_pivots

end
end CoupledNewtonData
end BasinCrisis
