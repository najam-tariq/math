import NT.DynamicalSystems.BasinCrisis.CoupledNewtonStageBudgets
import NT.DynamicalSystems.BasinCrisis.NewtonFreeDirectionOverlap
import NT.DynamicalSystems.BasinCrisis.NewtonTopCohomologyTrace

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 1400000 in
/-- The actual first three solved rows, with norm budgets on both
response directions. The bound on the free slow direction is
independent of the size of the residual. -/
theorem analytic_coupled_newton_top_budget_witness {R S T γ τ α K E : ℝ}
    (hT : 0 < T) (hTS : T < S) (hSR : S < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hRS₁ : R-S ≤ 1) (hST₁ : S-T ≤ 1)
    (hRS : newtonGapCost R S p γ ≤ K) (hST : newtonGapCost S T p γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic R)) (Λ : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖)
    (hB : NewtonColumnsBound B K) (hr : NewtonResidualsBound B E)
    (hslow : ∀ xm, newtonFast α Λ xm = -B.fm →
      K⁻¹ ≤ ‖newtonMean (hT.trans (hTS.trans hSR)) (B.slowColumnM xm)‖)
    (htangent :
      let ψ := newtonRestrict hSR.le
      let mR := newtonMean (hT.trans (hTS.trans hSR))
      let mS := newtonMean (hT.trans hTS)
      ∀ x0 xm xv, newtonFast α Λ x0 = B.fastRhs → newtonFast α Λ xm = -B.fm →
        newtonFast α Λ xv = -B.fv →
        let KR := B.reduceSlow mR x0 xm xv
        ∀ yv, newtonMean (hT.trans hTS) yv = 0 →
          newtonCohomology S α yv = ψ KR.slowv →
          ‖yv.val‖ ≤ (newtonGapCost R S p γ) * ‖KR.slowv.val‖ →
          K⁻¹ ≤ ‖mS ((B.map ψ).tangentColumn (mapSlow ψ KR) yv)‖) :
    let ψ := newtonRestrict hSR.le
    let φ := newtonRestrict hTS.le
    let BT := (B.map ψ).map φ
    let ΛT := φ (ψ Λ)
    ∃ p0 pq : NewtonDirections (NewtonAnalytic T),
      (∀ q : ℂ, BT.NewtonTopRows (newtonFast α ΛT) (newtonCohomology T α) (p0 + q • pq)) ∧
      newtonMean hT p0.2.1 = 0 ∧ newtonMean hT pq.2.1 = 1 ∧
      newtonMean hT p0.2.2.1 = 0 ∧ newtonMean hT pq.2.2.1 = 0 ∧
      newtonDirectionSize p0 ≤ K^26*E ∧ newtonDirectionSize pq ≤ K^16 ∧
      ∃ x0 xm xv : NewtonAnalytic R, newtonFast α Λ x0 = B.fastRhs ∧
        newtonFast α Λ xm = -B.fm ∧ newtonFast α Λ xv = -B.fv ∧
        ∃ F : NewtonFreeOverlapSolution (α:=α) B
          (B.reduceSlow (newtonMean (hT.trans (hTS.trans hSR))) x0 xm xv) hSR.le hTS.le hT,
          pq = F.direction ∧
          ∃ H : NewtonTopCohomologyTrace (α:=α) (B.map ψ)
            (mapSlow ψ (B.reduceSlow (newtonMean (hT.trans (hTS.trans hSR))) x0 xm xv)) hT hTS.le,
            p0 = H.particular ∧ pq = H.free := by
  let ψ := newtonRestrict hSR.le
  let φ := newtonRestrict hTS.le
  let mR := newtonMean (hT.trans (hTS.trans hSR))
  let mS := newtonMean (hT.trans hTS)
  let mT := newtonMean hT
  let BS := B.map ψ
  let BT := BS.map φ
  let ΛS := ψ Λ
  let ΛT := φ ΛS
  have hK₀ : 0 < K := by linarith
  obtain ⟨x0, hx0, hx0B⟩ := newton_analytic_fast_solve (α := α) Λ B.fastRhs hΛ
  obtain ⟨xm, hxm, hxmB⟩ := newton_analytic_fast_solve (α := α) Λ (-B.fm) hΛ
  obtain ⟨xv, hxv, hxvB⟩ := newton_analytic_fast_solve (α := α) Λ (-B.fv) hΛ
  let KR := B.reduceSlow mR x0 xm xv
  let KS := mapSlow ψ KR
  let KT := mapSlow φ KS
  have hm0 : ∀ x, mS (ψ x) = mR x := fun _ => rfl
  have hm1 : ∀ x, mT (φ x) = mS x := fun _ => rfl
  have hfast_le (f : NewtonAnalytic R) (a : ℝ) (ha : ‖f.val‖ ≤ a) : (2/3)*‖f.val‖ ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2/3:ℝ) ≤ 1) (norm_nonneg _)).trans (by simpa using ha)
  have hslowP := hslow xm hxm
  have hKR : NewtonSlowBudget KR K E :=
    reduceSlow_budget _ hK hE B hB hr x0 xm xv
      (hx0B.trans (hfast_le _ _ hr.fast))
      (hxmB.trans (hfast_le _ _ (by simpa only [Subalgebra.coe_neg, norm_neg] using hB.fm)))
      (hxvB.trans (hfast_le _ _ (by simpa only [Subalgebra.coe_neg, norm_neg] using hB.fv))) hslowP
  have hKS := newtonSlowBudget_map hKR hSR.le
  obtain ⟨hz0, hzv⟩ := B.reduceSlow_mean mR x0 xm xv (newtonMean_pivot_nonzero _ hK₀ _ hslowP)
  obtain ⟨y0, hmy0, hy0, hy0B⟩ := newton_cohomology_of_budget (hT.trans hTS) hSR hRS₁ hγ hα hp hRS KR.slow0 hz0
  obtain ⟨yv, hmyv, hyv, hyvB⟩ := newton_analytic_cohomology_loss (hT.trans hTS) hSR hRS₁ hγ hα hp KR.slowv hzv
  have hyvTight : ‖yv.val‖ ≤ newtonGapCost R S p γ * ‖KR.slowv.val‖ := hyvB.trans_eq (by unfold newtonGapCost; ring)
  have hy0b : ‖y0.val‖ ≤ K^8*E := hy0B.trans
    (show K*‖KR.slow0.val‖ ≤ _ from (mul_le_mul_of_nonneg_left hKR.slow0 hK₀.le).trans_eq (by ring))
  have hyvb : ‖yv.val‖ ≤ K^9 := hyvTight.trans
    ((mul_le_mul hRS hKR.slowv (norm_nonneg _) hK₀.le).trans_eq (by ring))
  let WS := BS.reduceTangent mS KS y0 yv
  let WT := mapTangent φ WS
  have htanP := htangent x0 xm xv hx0 hxm hxv yv hmyv hyv hyvTight
  obtain ⟨hzt0, hztq⟩ := BS.reduceTangent_mean mS KS y0 yv
    (newtonMean_pivot_nonzero _ hK₀ _ htanP)
  have hWS : NewtonTangentBudget WS K E :=
    reduceTangent_budget _ hK hE BS (newtonColumnsBound_map hB hSR.le)
      (newtonResidualsBound_map hr hSR.le) KS hKS y0 yv hy0b hyvb htanP
  obtain ⟨t0, hmt0, ht0, ht0B⟩ := newton_cohomology_of_budget hT hTS hST₁ hγ hα hp hST WS.tangent0 hzt0
  obtain ⟨tq, hmtq, htq, htqB⟩ := newton_cohomology_of_budget hT hTS hST₁ hγ hα hp hST WS.tangentq hztq
  have ht0b : ‖t0.val‖ ≤ K^26*E := ht0B.trans
    ((mul_le_mul_of_nonneg_left hWS.tangent0 hK₀.le).trans_eq (by ring))
  have htqb : ‖tq.val‖ ≤ K^16 := htqB.trans
    ((mul_le_mul_of_nonneg_left hWS.tangentq hK₀.le).trans_eq (by ring))
  let x0T := φ (ψ x0)
  let xmT := φ (ψ xm)
  let xvT := φ (ψ xv)
  have hKT : BT.reduceSlow mT x0T xmT xvT = KT := by
    change (BS.map φ).reduceSlow mT (φ (ψ x0)) (φ (ψ xm)) (φ (ψ xv)) = _
    rw [map_slow_reduction φ BS mS mT hm1, map_slow_reduction ψ B mR mS hm0]
  have hWT : BT.reduceTangent mT KT (φ y0) (φ yv) = WT :=
    map_tangent_reduction φ BS mS mT hm1 KS y0 yv
  have ftransport (x : NewtonAnalytic R) : newtonFast α ΛT (φ (ψ x)) = φ (ψ (newtonFast α Λ x)) := rfl
  have ctransport (y : NewtonAnalytic S) : newtonCohomology T α (φ y) = φ (newtonCohomology S α y) := rfl
  have hx0T : newtonFast α ΛT x0T = BT.fastRhs := by
    change _ = φ (ψ B.fastRhs)
    rw [ftransport, hx0]
  have hxmT : newtonFast α ΛT xmT = -BT.fm := by
    change _ = -(φ (ψ B.fm))
    rw [ftransport, hxm, map_neg, map_neg]
  have hxvT : newtonFast α ΛT xvT = -BT.fv := by
    change _ = -(φ (ψ B.fv))
    rw [ftransport, hxv, map_neg, map_neg]
  have hy0T : newtonCohomology T α (φ y0) = (BT.reduceSlow mT x0T xmT xvT).slow0 := by
    rw [ctransport, hy0, hKT]
    rfl
  have hyvT : newtonCohomology T α (φ yv) = (BT.reduceSlow mT x0T xmT xvT).slowv := by
    rw [ctransport, hyv, hKT]
    rfl
  have ht0T : newtonCohomology T α t0 =
      (BT.reduceTangent mT (BT.reduceSlow mT x0T xmT xvT) (φ y0) (φ yv)).tangent0 := by
    rw [hKT, hWT, ht0]
    rfl
  have htqT : newtonCohomology T α tq =
      (BT.reduceTangent mT (BT.reduceSlow mT x0T xmT xvT) (φ y0) (φ yv)).tangentq := by
    rw [hKT, hWT, htq]
    rfl
  have ht (q : ℂ) := BT.coupled_newton_top_rows mT (newtonFast α ΛT) (newtonCohomology T α)
    (newtonCohomology_one T α) x0T xmT xvT hx0T hxmT hxvT (φ y0) (φ yv) hy0T hyvT t0 tq ht0T htqT q
  let p0 := direction0 KT WT (φ y0) (φ yv) t0
  let pq := directionq KT WT (φ yv) tq
  have hmy0T : mT (φ y0) = 0 := hmy0
  have hmyvT : mT (φ yv) = 0 := hmyv
  have hKTb := newtonSlowBudget_map hKS hTS.le
  have hWTb := newtonTangentBudget_map hWS hTS.le
  have h0size := direction0_budget hK hE KT WT hKTb hWTb (φ y0) (φ yv) t0
    ((newtonRestrict_val_norm_le hTS.le y0).trans hy0b) ((newtonRestrict_val_norm_le hTS.le yv).trans hyvb) ht0b
  have hqsize := directionq_budget hK KT WT hKTb hWTb (φ yv) tq
    ((newtonRestrict_val_norm_le hTS.le yv).trans hyvb) htqb
  refine ⟨p0, pq, ?_, ?_, ?_, hmt0, hmtq, h0size, hqsize,?_⟩
  · intro q
    simpa only [hKT, hWT] using ht q
  · change mT (φ y0 + WT.v0 • φ yv) = 0
    simp only [map_add, map_smul, hmy0T, hmyvT, smul_zero, add_zero]
  · change mT (WT.vq • φ yv + 1) = 1
    simp only [map_add, map_smul, hmyvT, smul_zero, mT, newtonMean_one, zero_add]

  · let H : NewtonTopCohomologyTrace (α:=α) BS KS hT hTS.le :=
      ⟨y0,yv,t0,tq,hmy0,hmyv,hy0,hyv,hmt0,hmtq,ht0,htq⟩
    exact ⟨x0,xm,xv,hx0,hxm,hxv,⟨yv,tq,hmyv,hyv,hmtq,htq⟩,rfl,H,rfl,rfl⟩

set_option maxHeartbeats 950000 in
/-- The quantitative top-row solve, forgetting the auxiliary normalized
free responses when no transfer to another width is needed. -/
theorem analytic_coupled_newton_top_budget {R S T γ τ α K E : ℝ}
    (hT : 0 < T) (hTS : T < S) (hSR : S < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (hRS₁ : R-S ≤ 1) (hST₁ : S-T ≤ 1)
    (hRS : newtonGapCost R S p γ ≤ K) (hST : newtonGapCost S T p γ ≤ K)
    (B : CoupledNewtonData (NewtonAnalytic R)) (Λ : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖)
    (hB : NewtonColumnsBound B K) (hr : NewtonResidualsBound B E)
    (hslow : ∀ xm, newtonFast α Λ xm = -B.fm →
      K⁻¹ ≤ ‖newtonMean (hT.trans (hTS.trans hSR)) (B.slowColumnM xm)‖)
    (htangent :
      let ψ := newtonRestrict hSR.le
      let mR := newtonMean (hT.trans (hTS.trans hSR))
      let mS := newtonMean (hT.trans hTS)
      ∀ x0 xm xv, newtonFast α Λ x0 = B.fastRhs → newtonFast α Λ xm = -B.fm →
        newtonFast α Λ xv = -B.fv →
        let KR := B.reduceSlow mR x0 xm xv
        ∀ yv, newtonMean (hT.trans hTS) yv = 0 →
          newtonCohomology S α yv = ψ KR.slowv →
          ‖yv.val‖ ≤ (newtonGapCost R S p γ) * ‖KR.slowv.val‖ →
          K⁻¹ ≤ ‖mS ((B.map ψ).tangentColumn (mapSlow ψ KR) yv)‖) :
    let ψ := newtonRestrict hSR.le
    let φ := newtonRestrict hTS.le
    let BT := (B.map ψ).map φ
    let ΛT := φ (ψ Λ)
    ∃ p0 pq : NewtonDirections (NewtonAnalytic T),
      (∀ q : ℂ, BT.NewtonTopRows (newtonFast α ΛT) (newtonCohomology T α) (p0 + q • pq)) ∧
      newtonMean hT p0.2.1 = 0 ∧ newtonMean hT pq.2.1 = 1 ∧
      newtonMean hT p0.2.2.1 = 0 ∧ newtonMean hT pq.2.2.1 = 0 ∧
      newtonDirectionSize p0 ≤ K^26*E ∧ newtonDirectionSize pq ≤ K^16 := by
  obtain ⟨p0,pq,ht,hm0,hmq,ht0,htq,h0,hq,_⟩ := analytic_coupled_newton_top_budget_witness
    hT hTS hSR hγ hα hp hK hE hRS₁ hST₁ hRS hST B Λ hΛ hB hr hslow htangent
  exact ⟨p0,pq,ht,hm0,hmq,ht0,htq,h0,hq⟩

#print axioms analytic_coupled_newton_top_budget_witness
#print axioms analytic_coupled_newton_top_budget

end
end CoupledNewtonData
end BasinCrisis
