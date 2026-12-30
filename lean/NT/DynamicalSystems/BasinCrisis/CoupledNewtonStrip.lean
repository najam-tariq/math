import NT.DynamicalSystems.BasinCrisis.CoupledNewtonNaturality
import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticStrip

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem newtonMean_one {s : ℝ} (hs : 0 < s) : newtonMean hs 1 = 1 := stripMean_one hs

/-- Actual analytic assembly of the fast, slow and tangent rows. The
fast solves stay on `R`, the two slow responses live on `S`, and the
two tangent responses live on `T`. Both nonzero pivot hypotheses are
stated in terms of those exact responses and the integral means. -/
theorem analytic_coupled_newton_top {R S T γ τ α : ℝ}
    (hT : 0 < T) (hTS : T < S) (hSR : S < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (B : CoupledNewtonData (NewtonAnalytic R)) (Λ : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖)
    (hslow : ∀ xm, newtonFast α Λ xm = -B.fm →
      newtonMean (hT.trans (hTS.trans hSR)) (B.slowColumnM xm) ≠ 0)
    (htangent :
      let ψ := newtonRestrict hSR.le
      let mR := newtonMean (hT.trans (hTS.trans hSR))
      let mS := newtonMean (hT.trans hTS)
      ∀ x0 xm xv, newtonFast α Λ x0 = B.fastRhs → newtonFast α Λ xm = -B.fm →
        newtonFast α Λ xv = -B.fv →
        let K := B.reduceSlow mR x0 xm xv
        ∀ yv, newtonMean (hT.trans hTS) yv = 0 →
          newtonCohomology S α yv = ψ K.slowv →
          mS ((B.map ψ).tangentColumn (mapSlow ψ K) yv) ≠ 0) :
    let ψ := newtonRestrict hSR.le
    let φ := newtonRestrict hTS.le
    let BT := (B.map ψ).map φ
    let ΛT := φ (ψ Λ)
    ∃ p0 pq : NewtonDirections (NewtonAnalytic T),
      (∀ q : ℂ, BT.NewtonTopRows (newtonFast α ΛT) (newtonCohomology T α) (p0 + q • pq)) ∧
      newtonMean hT p0.2.1 = 0 ∧ newtonMean hT pq.2.1 = 1 ∧
      newtonMean hT p0.2.2.1 = 0 ∧ newtonMean hT pq.2.2.1 = 0 := by
  let ψ := newtonRestrict hSR.le
  let φ := newtonRestrict hTS.le
  let mR := newtonMean (hT.trans (hTS.trans hSR))
  let mS := newtonMean (hT.trans hTS)
  let mT := newtonMean hT
  let BS := B.map ψ
  let BT := BS.map φ
  let ΛS := ψ Λ
  let ΛT := φ ΛS
  obtain ⟨x0, hx0, _⟩ := newton_analytic_fast_solve (α := α) Λ B.fastRhs hΛ
  obtain ⟨xm, hxm, _⟩ := newton_analytic_fast_solve (α := α) Λ (-B.fm) hΛ
  obtain ⟨xv, hxv, _⟩ := newton_analytic_fast_solve (α := α) Λ (-B.fv) hΛ
  let KR := B.reduceSlow mR x0 xm xv
  let KS := mapSlow ψ KR
  let KT := mapSlow φ KS
  have hm0 : ∀ x, mS (ψ x) = mR x := fun _ => rfl
  have hm1 : ∀ x, mT (φ x) = mS x := fun _ => rfl
  obtain ⟨hz0, hzv⟩ := B.reduceSlow_mean mR x0 xm xv (hslow xm hxm)
  obtain ⟨y0, hmy0, hy0⟩ := newton_analytic_cohomology_solve (hT.trans hTS) hSR hγ hα KR.slow0 hz0
  obtain ⟨yv, hmyv, hyv⟩ := newton_analytic_cohomology_solve (hT.trans hTS) hSR hγ hα KR.slowv hzv
  let WS := BS.reduceTangent mS KS y0 yv
  let WT := mapTangent φ WS
  obtain ⟨hzt0, hztq⟩ := BS.reduceTangent_mean mS KS y0 yv
    (htangent x0 xm xv hx0 hxm hxv yv hmyv hyv)
  obtain ⟨t0, hmt0, ht0⟩ := newton_analytic_cohomology_solve hT hTS hγ hα WS.tangent0 hzt0
  obtain ⟨tq, hmtq, htq⟩ := newton_analytic_cohomology_solve hT hTS hγ hα WS.tangentq hztq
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
  refine ⟨p0, pq, ?_, ?_, ?_, hmt0, hmtq⟩
  · intro q
    simpa only [hKT, hWT] using ht q
  · change mT (φ y0 + WT.v0 • φ yv) = 0
    simp only [map_add, map_smul, hmy0T, hmyvT, smul_zero, add_zero]
  · change mT (WT.vq • φ yv + 1) = 1
    simp only [map_add, map_smul, hmyvT, smul_zero, mT, newtonMean_one, zero_add]

/-- Finish the height-scale row using the mean of the logarithmic
response. The response operator may already shrink the strip, so this
stage does not assume that differentiation preserves strip width. -/
theorem analytic_coupled_newton_finish {T H S γ τ α : ℝ}
    (hS : 0 < S) (hSH : S < H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (B : CoupledNewtonData (NewtonAnalytic T)) (Λ : NewtonAnalytic T)
    (p0 pq : NewtonDirections (NewtonAnalytic T))
    (htop : ∀ q : ℂ, B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) (p0 + q • pq))
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g : NewtonAnalytic H) (hJ : newtonMean (hS.trans hSH) (J pq) ≠ 0) :
    ∃ (q : ℂ) (η : NewtonAnalytic S),
      B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) (p0 + q • pq) ∧
      newtonMean hS η = 0 ∧
      newtonCohomology S α η + newtonRestrict hSH.le (J (p0 + q • pq)) =
        newtonRestrict hSH.le g := by
  let m := newtonMean (hS.trans hSH)
  let ψ := newtonRestrict hSH.le
  let q := m (g - J p0) / m (J pq)
  have hz : m (g - J p0 - q • J pq) = 0 := mean_pivot_normalize m _ _ hJ
  obtain ⟨η, hm, he⟩ := newton_analytic_cohomology_solve hS hSH hγ hα (g - J p0 - q • J pq) hz
  refine ⟨q, η, htop q, hm, ?_⟩
  change newtonCohomology S α η + ψ (J (p0 + q • pq)) = ψ g
  rw [he]
  simp only [map_sub, map_add, map_smul]
  abel

#print axioms analytic_coupled_newton_top
#print axioms analytic_coupled_newton_finish

end
end CoupledNewtonData
end BasinCrisis
