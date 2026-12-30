import NT.DynamicalSystems.BasinCrisis.NewtonNormalizedCubicComparison
import NT.DynamicalSystems.BasinCrisis.ActualSmallMovingBarrier

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

set_option maxHeartbeats 2000000 in
/-- A requested barrier tolerance gives a common threshold
on the local perturbation, graph width, and analytic chart
cost. The threshold is fixed before choosing the angle, lift,
or continued circle. No small third derivative of the already
normalized map is assumed. -/
theorem actual_moving_barrier_threshold_from_local_jets
    (δ ε η : ℝ) (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (target : ℝ) (hTarget : 0<target) (k : ℕ) (hk : 1≤k) :
    ∃ t>0, ∀ {s α D : ℝ} {x : NewtonLimitState s},
      ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)),
        b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (_hReal : x.Real)
        (_hRoom : dist x (newtonActiveSeed s α)≤D),
        newtonAxisJetFactor 3 s*D≤t → D<b.rIn →
      ∀ (R σ w τ : ℝ) (L : PhysicalSheetInput→LiftState),
        b.rOut<R → σ∈Icc 0 t → w∈Icc 0 t →
        ContDiffOn ℝ 4 L (physicalLocalCylinder (0,(0,α)) R) →
        (∀ p∈physicalLocalCylinder (0,(0,α)) R, ∀ j : ℕ, j≤4 →
          ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖≤σ) →
        (∀ p∈physicalLocalCylinder (0,(0,α)) R, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
      ∀ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
        (∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z) →
        (∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1) →
        (∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) →
        let G := Y.normalizedBarrierMap hs hd _hRoom L S.graph
        (∀ θ, HasDerivAt (fun y : ℝ => (G (0,θ,y)).2.2) 1 0) →
        ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
          (∀ θ, movingBarrierMultiplier G θ*l (θ+α)=l θ+movingBarrierForcing G θ) ∧
          (∀ θ, ‖l θ‖≤target) ∧ (∀ θ, ‖deriv l θ‖≤target) ∧
          (∀ θ, ‖deriv (deriv l) θ‖≤target) ∧
          ∀ θ, shiftedFeedbackHeight G (movingBarrierGraph l) 0 θ 0=0 ∧
            HasDerivAt (fun z => shiftedFeedbackHeight G (movingBarrierGraph l) z θ 0) 0 0 := by
  obtain ⟨A,B,hA,hB,hAxis⟩ := actual_normalized_axis_cubic_from_local_jets δ ε η b0
  let Bk := max B (4*(k:ℝ)+1)
  have hBk : 1≤Bk := hB.trans (le_max_left _ _)
  let M := Bk+1
  let T : MovingBarrierSeriesMajorants (Real.exp (-Real.log 2)) (M+M^2) := {}
  let C := max 1 (max (∑' n,T.term n) (max (∑' n,T.first n) (∑' n,T.second n)))
  have hC : 1≤C := le_max_left _ _
  have hC₀ : 0<C := zero_lt_one.trans_le hC
  let e := min 1 (target/C)
  have he : 0<e := lt_min zero_lt_one (div_pos hTarget hC₀)
  have he₁ : e≤1 := min_le_left _ _
  have heC : e*C≤target := (le_div_iff₀ hC₀).mp (min_le_right _ _)
  obtain ⟨t,ht,ht₁,htBudget⟩ := normalizedAxisCubicBudget_small A Bk hA hBk e he
  refine ⟨t,ht,fun {s α D x} b hi ho Y hs hd hReal hRoom hCost hdb R σ w τ L hR hσ hw hLC hLoc hDeck
    S hgDeck hS hK => ?_⟩
  dsimp only
  intro hUnit
  have hD : 0≤D := (dist_nonneg).trans hRoom
  have hSmall : newtonAxisJetFactor 3 s*D≤1/2 := (hCost.trans ht₁).trans (by norm_num)
  have ha : 17*(newtonAxisJetFactor 3 s*D)≤1 :=
    (mul_le_mul_of_nonneg_left (hCost.trans ht₁) (by norm_num : (0:ℝ)≤17)).trans_eq (by norm_num)
  have hw₁ : w≤1 := ((hw.2.trans ht₁).trans (by norm_num))
  obtain ⟨hF,hNear,hSize⟩ := hAxis b hi ho Y hs hd hReal hRoom hSmall ha hdb k R σ w τ L
    hR hσ.1 hw.1 hw₁ hLC hLoc S hS hK
  let E := normalizedAxisCubicBudget s D A Bk σ w
  have hE : E≤e := (htBudget s D σ w hD hd.le hσ hw hCost).2
  have hM : 1≤M := hBk.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨l,hp,hc,heq,h₀,h₁,h₂,hDouble⟩ :=
    actual_moving_barrier_small_through_two b Y hs hd hRoom hdb hReal hSmall L S hF hgDeck
      (physicalSlabLocalLift_phase_deck k δ ε η b hR L hDeck) hS hK hUnit hk he.le he₁ hM
      (fun θ j hj => (hNear θ j hj).trans hE)
      (fun θ j hj hj' => (hSize θ j hj hj').trans (add_le_add (le_refl Bk) (hE.trans he₁)))
  refine ⟨l,hp,hc,heq,?_,?_,?_,hDouble⟩
  · intro θ
    exact (h₀ θ).trans ((mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) he.le).trans heC)
  · intro θ
    exact (h₁ θ).trans ((mul_le_mul_of_nonneg_left
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) he.le).trans heC)
  · intro θ
    exact (h₂ θ).trans ((mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) he.le).trans heC)

#print axioms actual_moving_barrier_threshold_from_local_jets

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
