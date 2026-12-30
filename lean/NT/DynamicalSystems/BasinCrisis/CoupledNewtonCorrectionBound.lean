import NT.DynamicalSystems.BasinCrisis.CoupledNewtonQuantified

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 900000 in
/-- Complete quantitative correction on nested strips. The third
pivot and the log response norm are measured on the intermediate
height strip, not on the original strip. -/
theorem analytic_coupled_newton_finish_budget {T H S γ τ α K E : ℝ}
    (hS : 0 < S) (hSH : S < H) (hδ : H-S ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hGap : newtonGapCost H S p γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic T)) (Λ : NewtonAnalytic T)
    (p0 pq : NewtonDirections (NewtonAnalytic T))
    (htop : ∀ q : ℂ, B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) (p0+q • pq))
    (hp0 : newtonDirectionSize p0 ≤ K^26*E) (hpq : newtonDirectionSize pq ≤ K^16)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hJ : ∀ v, ‖(J v).val‖ ≤ K*newtonDirectionSize v)
    (g : NewtonAnalytic H) (hg : ‖g.val‖ ≤ E)
    (hPivot : K⁻¹ ≤ ‖newtonMean (hS.trans hSH) (J pq)‖) :
    ∃ (q : ℂ) (η : NewtonAnalytic S),
      B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) (p0+q • pq) ∧
      newtonMean hS η = 0 ∧
      newtonCohomology S α η + newtonRestrict hSH.le (J (p0+q • pq)) =
        newtonRestrict hSH.le g ∧ ‖q‖ ≤ K^29*E ∧
      newtonDirectionSize (p0+q • pq) ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E := by
  let m := newtonMean (hS.trans hSH)
  let ψ := newtonRestrict hSH.le
  let q := m (g-J p0) / m (J pq)
  let f := g-J p0-q • J pq
  have hk : 0 < K := by linarith
  have hJ0 : ‖(J p0).val‖ ≤ K^27*E :=
    ((hJ p0).trans (mul_le_mul_of_nonneg_left hp0 hk.le)).trans_eq (by ring)
  have hJq : ‖(J pq).val‖ ≤ K^17 :=
    ((hJ pq).trans (mul_le_mul_of_nonneg_left hpq hk.le)).trans_eq (by ring)
  have hx : ‖(g-J p0).val‖ ≤ K^28*E := by
    have h0 : E ≤ K^27*E := by
      simpa only [pow_zero, one_mul] using budget_weight_mono hK hE (i:=0) (j:=27) (by decide)
    exact (norm_sub_le _ _).trans ((add_le_add (hg.trans h0) hJ0).trans (budget_double hK hE 27))
  have hq : ‖q‖ ≤ K^29*E :=
    ((newtonMean_div_bound _ hk (g-J p0) (J pq) hPivot).trans
      (mul_le_mul_of_nonneg_left hx hk.le)).trans_eq (by ring)
  have hη0 : ‖f.val‖ ≤ K^47*E := by
    have hr : ‖(q • J pq).val‖ ≤ K^(29+17)*E := newtonBudget_smul_left_weight hK hq hJq
    have hf : ‖(g-J p0).val‖ ≤ K^46*E := hx.trans (budget_weight_mono hK hE (by decide))
    exact (norm_sub_le _ _).trans ((add_le_add hf hr).trans (budget_double hK hE 46))
  have hpSize : newtonDirectionSize (p0+q • pq) ≤ K^46*E := by
    have hs : ‖q‖*newtonDirectionSize pq ≤ K^(16+29)*E := by
      rw [mul_comm]
      exact budget_product hK (norm_nonneg _) (newtonDirectionSize_nonneg _) hpq hq
    exact (newtonDirectionSize_add_smul p0 pq q).trans
      ((add_le_add (hp0.trans (budget_weight_mono hK hE (by decide))) hs).trans (budget_double hK hE 45))
  have hz : m f = 0 := mean_pivot_normalize m _ _ (newtonMean_pivot_nonzero _ hk _ hPivot)
  obtain ⟨η, hη, he, hηB⟩ := newton_cohomology_of_budget hS hSH hδ hγ hα hp hGap f hz
  have hηSize : ‖η.val‖ ≤ K^48*E :=
    (hηB.trans (mul_le_mul_of_nonneg_left hη0 hk.le)).trans_eq (by ring)
  refine ⟨q,η,htop q,hη,?_,hq,hpSize,hηSize⟩
  change newtonCohomology S α η + ψ (J (p0+q • pq)) = ψ g
  rw [he]
  dsimp only [f]
  simp only [map_add,map_smul,map_sub]
  abel

#print axioms analytic_coupled_newton_finish_budget

end
end CoupledNewtonData
end BasinCrisis
