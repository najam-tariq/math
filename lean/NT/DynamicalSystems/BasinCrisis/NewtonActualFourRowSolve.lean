import NT.DynamicalSystems.BasinCrisis.NewtonLiteralTopSolve
import NT.DynamicalSystems.BasinCrisis.NewtonRealSolvedStep

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

structure NewtonLogSolveWidths (T H U : ℝ) : Prop where
  pos : 0 < U
  response : U < H
  direction : H < T
  gap : H-U ≤ 1

set_option maxHeartbeats 1400000 in
/-- The three pivot bounds give the coupled correction. The third
pivot is supplied on the normalized free response produced by the
top solver, and the same direction is used for the log row. -/
theorem four_row_budget_of_pivots
    {s M T H U V α ε ρ γ τ K E : ℝ} {n : ℕ}
    (W : NewtonTopSolveWidths s M T) (L : NewtonLogSolveWidths T H U)
    (hV : 0 < V) (hVs : V < s) (hGap : s-V ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hK : 2 ≤ K) (hE : 0 ≤ E) (hKs : K⁻¹ ≤ ε/2)
    (hGap₁ : newtonGapCost s M n γ ≤ K) (hGap₂ : newtonGapCost M T n γ ≤ K)
    (hGap₃ : newtonGapCost H U n γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖) (hNear : NearFirstTwoPivots B ε ((6+4*ε)*ρ))
    (hCoef : NewtonColumnsBound B K) (hRhs : NewtonResidualsBound B E)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hJ : ∀ p, ‖(J p).val‖ ≤ K*newtonDirectionSize p)
    (g : NewtonAnalytic H) (hg : ‖g.val‖ ≤ E)
    (hThird : ∀ x0 xm xv, newtonFast α Λ x0 = B.fastRhs →
      newtonFast α Λ xm = -B.fm → newtonFast α Λ xv = -B.fv →
      let S := B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv
      ∀ F : NewtonFreeOverlapSolution (α:=α) B S W.source.le W.active.le W.pos,
        K⁻¹ ≤ ‖newtonMean (L.pos.trans L.response) (J F.direction)‖) :
    let φ := newtonRestrict W.to_source.le
    ∃ (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U),
      (B.map φ).NewtonTopRows (newtonFast α (φ Λ)) (newtonCohomology T α) p ∧
      newtonMean L.pos η = 0 ∧
      newtonCohomology U α η + newtonRestrict L.response.le (J p) = newtonRestrict L.response.le g ∧
      newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E ∧
      ∃ x0 xm xv : NewtonAnalytic s, newtonFast α Λ x0 = B.fastRhs ∧
        newtonFast α Λ xm = -B.fm ∧ newtonFast α Λ xv = -B.fv ∧
        ∃ C : NewtonTopCohomologyTrace (α:=α) (B.map (newtonRestrict W.source.le))
          (mapSlow (newtonRestrict W.source.le)
            (B.reduceSlow (newtonMean (W.pos.trans W.to_source)) x0 xm xv)) W.pos W.active.le,
          ∃ q : ℂ, p = C.particular+q • C.free ∧
            K⁻¹ ≤ ‖newtonMean (L.pos.trans L.response) (J C.free)‖ := by
  let φ := newtonRestrict W.to_source.le
  obtain ⟨p0,pq,hRows,hp0,hpq,x0,xm,xv,hx0,hxm,hxv,active,hactive,C,hC0,hCq⟩ :=
    actual_top_solve_of_pivots W hV hVs hGap hγ hα hn hε hρ hK hE hKs
      hGap₁ hGap₂ B Λ hΛ hNear hCoef hRhs tests
  have hpivot : K⁻¹ ≤ ‖newtonMean (L.pos.trans L.response) (J pq)‖ :=
    (hThird x0 xm xv hx0 hxm hxv active).trans_eq
      (congrArg (fun p => ‖newtonMean (L.pos.trans L.response) (J p)‖) hactive.symm)
  obtain ⟨q,η,ht,hm,hs,_,hp,hη⟩ := analytic_coupled_newton_finish_budget
    L.pos L.response L.gap hγ hα hn hK hE hGap₃ (B.map φ) (φ Λ) p0 pq hRows hp0 hpq J hJ g hg hpivot
  exact ⟨p0+q • pq,η,ht,hm,hs,hp,hη,x0,xm,xv,hx0,hxm,hxv,C,q,
    by rw [← hC0,← hCq],by rwa [← hCq]⟩

#print axioms four_row_budget_of_pivots

end
end CoupledNewtonData
end BasinCrisis
