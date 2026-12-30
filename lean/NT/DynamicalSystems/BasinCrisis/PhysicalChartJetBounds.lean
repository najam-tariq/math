import NT.DynamicalSystems.BasinCrisis.SheetChartMapCloseness
import NT.DynamicalSystems.BasinCrisis.PhysicalSlabNeutral

namespace BasinCrisis

open Function Filter Set
open scoped BoundedContinuousFunction Topology
noncomputable section

/-- The horizontal displacement added by the inverse sheet chart. -/
def physicalGraphDisplacement (g : PhysicalSheetCenter→ℝ) (p : PhysicalSheetInput) :
    PhysicalSheetInput := (0,g p.1)

theorem physicalGraphDisplacement_contDiff {g : PhysicalSheetCenter→ℝ} {n : WithTop ℕ∞}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (physicalGraphDisplacement g) := by
  unfold physicalGraphDisplacement
  fun_prop

theorem physicalGraphDisplacement_jet_bound {L : PhysicalSheetInput→LiftState} {w τ : ℝ}
    (S : PhysicalSmoothZeroSheet L w τ) :
    UniformChartJets (physicalGraphDisplacement S.graph) 3 w := by
  let Q := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let I := ContinuousLinearMap.inr ℝ PhysicalSheetCenter ℝ
  let g : PhysicalSheetCenter→ℝ := S.graph
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one _ _ _
  intro p j hj
  have h := I.norm_iteratedFDeriv_comp_left
    ((S.smooth.comp Q.contDiff).contDiffAt (x:=p))
    (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (I ∘ (g ∘ Q)) p‖ ≤ _
  have hq : ‖iteratedFDeriv ℝ j (g ∘ Q) p‖ ≤ w := by
    rw [Q.iteratedFDeriv_comp_right S.smooth p (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ)).trans
      (S.jet_bound (Q p) j hj)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hI).trans hq)

theorem PhysicalSmoothZeroSheet.chart_map_jet_error
    {L : PhysicalSheetInput→LiftState} {ref : PhysicalSheetInput→PhysicalSheetInput}
    {w τ B σ : ℝ} (S : PhysicalSmoothZeroSheet L w τ)
    (hB : 1 ≤ B) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hσ : 0 ≤ σ)
    (hL : ContDiff ℝ 2 L) (hRef : ContDiff ℝ 3 ref)
    (hF : UniformChartJets (physicalSheetMap L-ref) 2 σ)
    (hR : UniformChartPositiveJets ref 3 B) :
    UniformChartJets ((sheetCoordinateMap (physicalSheetMap L) S.graph)-ref) 2
      (5*B*w+8*σ+2*w*(8*(B+σ))^2) := by
  let a := physicalGraphDisplacement S.graph
  have ha : ContDiff ℝ 2 a := physicalGraphDisplacement_contDiff (S.smooth.of_le (by norm_num))
  have hAa : UniformChartJets a 2 w := fun p j hj => physicalGraphDisplacement_jet_bound S p j (by omega)
  have hG : sheetGraphCoords S.graph=id+a := by
    funext p
    change (p.1,p.2+S.graph p.1)=(p.1+0,p.2+S.graph p.1)
    rw [add_zero]
  have hZ : sheetZeroCoords S.graph=id-a := by
    funext p
    change (p.1,p.2-S.graph p.1)=(p.1-0,p.2-S.graph p.1)
    rw [sub_zero]
  unfold sheetCoordinateMap
  rw [hG,hZ]
  exact chart_conjugation_jet_error hB hw hw₁ hσ (physicalSheetMap_contDiff hL) hRef ha hF hR hAa

/-- Uniform positive jets of the augmented physical reference,
with the one explicit cost of the linear horizontal expansion. -/
theorem physicalReferenceSheet_positive_three_jet_bound (δ ε η : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ,
      UniformChartPositiveJets (physicalSheetMap (physicalReferenceFamily k δ ε η)) 3
        (max B (4*(k:ℝ)+1)) := by
  obtain ⟨B,hB,hb⟩ := physicalReferenceCenter_four_jet_bound δ ε η
  refine ⟨B,hB,fun k p j hj₁ hj => ?_⟩
  let M : PhysicalSheetInput→L[ℝ] ℝ :=
    (4*(k:ℝ)+1) • ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ
  have hM : ‖M‖ ≤ 4*(k:ℝ)+1 := by
    rw [show ‖M‖ = ‖(4*(k:ℝ)+1:ℝ)‖ * ‖ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ‖ by rw [norm_smul]]
    have hpos : 0 ≤ (4*(k:ℝ)+1:ℝ) := by positivity
    rw [Real.norm_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (ContinuousLinearMap.norm_snd_le _ _ _)
  have hLinear (n : ℕ) (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n M p‖ ≤ 4*(k:ℝ)+1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ M = fun _ => M from funext fun _ => M.fderiv]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]; exact hM
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero]
      positivity
  change ‖iteratedFDeriv ℝ j (fun y : PhysicalSheetInput => (physicalReferenceCenter δ ε η y,M y)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk (physicalReferenceCenter_contDiff δ ε η j).contDiffAt M.contDiff.contDiffAt
    (by rfl : (j:WithTop ℕ∞) ≤ (j:WithTop ℕ∞)),ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hb p j hj₁ (by omega)) (hLinear j hj₁)

theorem physicalSheetMap_jet_error_of_split {L : PhysicalSheetInput→LiftState}
    (k : ℕ) (δ ε η : ℝ) {σ : ℝ} (hL : ContDiff ℝ 2 L)
    (hP : UniformChartJets (physicalSheetHorizontalResidual k L) 2 σ)
    (hY : UniformChartJets (physicalSheetForwardCenter L-physicalReferenceCenter δ ε η) 2 σ) :
    UniformChartJets (physicalSheetMap L-physicalSheetMap (physicalReferenceFamily k δ ε η)) 2 σ := by
  let Y := physicalSheetForwardCenter L-physicalReferenceCenter δ ε η
  let P := physicalSheetHorizontalResidual k L
  have hYc : ContDiff ℝ 2 Y :=
    (show ContDiff ℝ 2 (physicalSheetForwardCenter L) by unfold physicalSheetForwardCenter; fun_prop).sub
      (physicalReferenceCenter_contDiff δ ε η 2)
  have hPc : ContDiff ℝ 2 P := by unfold P physicalSheetHorizontalResidual; fun_prop
  intro p j hj
  change ‖iteratedFDeriv ℝ j (fun p : PhysicalSheetInput => (Y p,P p)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk hYc.contDiffAt hPc.contDiffAt (by exact_mod_cast hj),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (hY p j hj) (hP p j hj)

/-- On the inner slab, this quantitative (C^2) comparison holds
for the original physical map in the graph chart. The same constants
work across all centers with the fixed cutoff radii. -/
theorem physical_local_slab_chart_jet_error (δ ε η : ℝ)
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ (c : PhysicalSheetSlabCoordinates) (b : ContDiffBump c),
      b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (k : ℕ) (R σ w τ : ℝ) (L : PhysicalSheetInput→LiftState),
      b.rOut < R → 0 ≤ σ → 0 ≤ w → w ≤ 1 →
      ContDiffOn ℝ 4 L (physicalLocalCylinder c R) →
      (∀ p ∈ physicalLocalCylinder c R, ∀ j : ℕ, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) →
      ∀ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
      let D := max B (4*(k:ℝ)+1)
      let e := 16*A*σ
      let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
      ∀ p ∈ physicalLocalCylinder c b.rIn, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j ((sheetCoordinateMap (physicalSheetMap L) S.graph)-ref) p‖ ≤
          5*D*w+8*e+2*w*(8*(D+e))^2 := by
  obtain ⟨A,hA,hJet⟩ := physicalSlabLocalLift_jet_bounds_uniform b0
  obtain ⟨B,hB,hRef⟩ := physicalReferenceSheet_positive_three_jet_bound δ ε η
  refine ⟨A,B,hA,hB,fun c b hi ho k R σ w τ L hR hσ hw hw₁ hL hLoc S p hp j hj => ?_⟩
  let F := physicalSlabLocalLift k δ ε η b L
  let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  obtain ⟨hF,hP,hY⟩ := hJet c b hi ho k δ ε η R σ L hR hσ hL hLoc
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hRef₃ : ContDiff ℝ 3 ref := physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 3)
  have he := physicalSheetMap_jet_error_of_split k δ ε η hF₂
    (fun q n hn => hP q n (by omega)) (fun q n hn => hY q n (by omega))
  have hg := S.chart_map_jet_error (hB.trans (le_max_left _ _)) hw hw₁
    (show 0 ≤ 16*A*σ by positivity) hF₂ hRef₃ he (hRef k)
  have hp' : sheetGraphCoords S.graph p ∈ physicalLocalCylinder c b.rIn := hp
  have hLocChart := physicalSlab_chart_germ b k δ ε η L S.graph S.smooth.continuous hp'
  rw [show sheetZeroCoords S.graph (sheetGraphCoords S.graph p)=p from
    (sheetZeroHomeomorph S.graph S.smooth.continuous).right_inv p] at hLocChart
  have hLocError : (sheetCoordinateMap (physicalSheetMap F) S.graph-ref) =ᶠ[𝓝 p]
      (sheetCoordinateMap (physicalSheetMap L) S.graph-ref) :=
    hLocChart.sub (EventuallyEq.rfl)
  change ‖iteratedFDeriv ℝ j (sheetCoordinateMap (physicalSheetMap L) S.graph-ref) p‖ ≤ _
  rw [← (hLocError.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg p j hj

#print axioms physicalGraphDisplacement_jet_bound
#print axioms PhysicalSmoothZeroSheet.chart_map_jet_error
#print axioms physicalReferenceSheet_positive_three_jet_bound
#print axioms physicalSheetMap_jet_error_of_split
#print axioms physical_local_slab_chart_jet_error

end
end BasinCrisis
