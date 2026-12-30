import NT.DynamicalSystems.BasinCrisis.NewtonQuantitativeKernelTrace

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2200 in
/-- Run the actual top solver and retain its normalized free direction
with all three pivot lower bounds. The third-pivot hypothesis uses the
same free solve as the literal Newton correction. -/
theorem quantitative_kernel_of_pivot_tests
    {s M T V H α ε ρ γ τ K E : ℝ} {n : ℕ}
    (W : NewtonTopSolveWidths s M T) (hH : 0 < H)
    (hV : 0 < V) (hVs : V < s) (hGap : s-V ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hKslow : K⁻¹ ≤ ε/2)
    (h₁ : newtonGapCost s M n γ ≤ K) (h₂ : newtonGapCost M T n γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hNear : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (hCoef : NewtonColumnsBound B K) (hRhs : NewtonResidualsBound B E)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hThird : ∀ x0 xm xv, newtonFast α Λ x0 = B.fastRhs →
      newtonFast α Λ xm = -B.fm → newtonFast α Λ xv = -B.fv →
      let S := B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv
      ∀ F : NewtonFreeOverlapSolution (α:=α) B S W.source.le W.active.le W.pos,
        K⁻¹ ≤ ‖newtonMean hH (J F.direction)‖) :
    Nonempty (NewtonQuantitativeKernel (α:=α) (K:=K) W.pos
      (B.map (newtonRestrict W.to_source.le)) (newtonRestrict W.to_source.le Λ) J hH) := by
  obtain ⟨p0,pq,hRows,_,_,x0,xm,xv,hx0,hxm,hxv,F,hF,Q,hQ0,hQq⟩ :=
    actual_top_solve_of_pivots W hV hVs hGap hγ hα hn hε hρ hK hE hKslow
      h₁ h₂ B Λ hΛ hNear hCoef hRhs tests
  let c := (6+4*ε)*ρ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hKpos : 0 < K := by linarith
  have hp₁ : K⁻¹ ≤ ‖newtonMean (W.pos.trans W.to_source) (B.slowColumnM xm)‖ := by
    apply hKslow.trans
    apply analytic_slow_pivot_bound (W.pos.trans W.to_source) hε B Λ xm hΛ hxm
    have hf : (2/3)*‖B.fm.val‖ ≤ c := by
      have hh := mul_le_mul_of_nonneg_right (by norm_num : (2/3:ℝ) ≤ 1) (norm_nonneg B.fm.val)
      rw [one_mul] at hh
      exact hh.trans hNear.fm
    have hp : c*c ≤ c := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right tests.coeff hc
    have hm := (mul_le_mul hNear.D hf (by positivity) hc).trans hp
    exact (add_le_add hNear.sm hm).trans (by dsimp [c]; linarith [tests.slow])
  let m := newtonMean (W.pos.trans W.to_source)
  let r := newtonRestrict W.source.le
  let v := newtonRestrict W.active.le
  let S := B.reduceSlow m x0 xm xv
  let S' := mapSlow r S
  have hKhalf : K⁻¹ ≤ 1/2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hK
  have hQeq : newtonCohomology M α Q.yv = r S.slowv := Q.yvEq
  have hp₂ : K⁻¹ ≤ ‖newtonMean (W.pos.trans W.active) ((B.map r).tangentColumn S' Q.yv)‖ :=
    hKhalf.trans (tangent_pivot_from_overlap (W.pos.trans W.active) hV W.source.le hVs hGap
      hγ hα hn hε hc tests.coeff tests.slow B hNear Λ x0 xm xv hΛ hxm hxv tests.tangent
      Q.yv Q.yvMean hQeq)
  have hp₃ : K⁻¹ ≤ ‖newtonMean hH (J Q.free)‖ := by
    rw [← hQq,hF]
    exact hThird x0 xm xv hx0 hxm hxv F
  have hRows' (a : ℂ) := hRows a
  simp only [hQ0,hQq] at hRows'
  exact ⟨quantitative_kernel_of_top_trace W.source.le W.active.le hH hKpos B Λ
    x0 xm xv hΛ hxm hxv hp₁ Q hp₂ hRows' J hp₃⟩

#print axioms quantitative_kernel_of_pivot_tests

end
end CoupledNewtonData
end BasinCrisis
