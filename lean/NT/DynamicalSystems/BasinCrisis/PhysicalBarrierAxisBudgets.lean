import NT.DynamicalSystems.BasinCrisis.NewtonMovingBarrierAxis
import NT.DynamicalSystems.BasinCrisis.MovingBarrierSecondContact

set_option maxSynthPendingDepth 25
set_option synthInstance.maxHeartbeats 300000

namespace BasinCrisis

open Set Function Filter Real
open scoped Topology
noncomputable section

private def barrierFixedLinearInput : BarrierRealState→L[ℝ]PhysicalSheetInput :=
  let Z := ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  (Z.prod 0).prod X

private def barrierFixedLinearOutput : PhysicalSheetInput→L[ℝ]BarrierRealState :=
  let Z := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let X := ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ
  X.prod ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp Z)

private theorem barrierFixedLinearInput_norm : ‖barrierFixedLinearInput‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change max (max ‖p.2‖ ‖(0:ℝ×ℝ)‖) ‖p.1‖ ≤ 1*max ‖p.1‖ ‖p.2‖
  rw [norm_zero,max_eq_left (norm_nonneg _),max_comm,one_mul]

private theorem barrierFixedLinearOutput_norm : ‖barrierFixedLinearOutput‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change max ‖p.2‖ ‖p.1.1‖ ≤ 1*‖p‖
  rw [one_mul]
  exact max_le (norm_snd_le _) ((norm_fst_le _).trans (norm_fst_le _))

/-- Fixing the physical parameters and reordering the three
outputs cannot increase any jet error. -/
theorem barrierFixedMap_jet_bound_at {F : PhysicalSheetInput→PhysicalSheetInput}
    {m : ℕ} (hF : ContDiff ℝ m F) (a : ℝ×ℝ) (p : BarrierRealState) (j : ℕ) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (barrierFixedMap a F) p‖ ≤
      ‖iteratedFDeriv ℝ j F (barrierFixedInput a p)‖ := by
  let P := barrierFixedLinearInput
  let Q := barrierFixedLinearOutput
  let o : PhysicalSheetInput := ((0,a),0)
  let G : PhysicalSheetInput→PhysicalSheetInput := fun z => F (o+z)
  have e (q : BarrierRealState) : o+P q=barrierFixedInput a q := by
    change ((0+q.2,a+0),0+q.1)=_
    simp only [zero_add,add_zero,barrierFixedInput]
  have hG : ContDiff ℝ m G := hF.comp (contDiff_const.add contDiff_id)
  have eqn : barrierFixedMap a F=Q∘(G∘P) := by
    funext q
    change barrierFixedOutput (F (barrierFixedInput a q))=Q (F (o+P q))
    rw [e]
    rfl
  have hj' : (j:WithTop ℕ∞) ≤ (m:WithTop ℕ∞) := by exact_mod_cast hj
  rw [eqn]
  refine (Q.norm_iteratedFDeriv_comp_left (hG.comp P.contDiff).contDiffAt hj').trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) barrierFixedLinearOutput_norm).trans ?_
  rw [P.iteratedFDeriv_comp_right hG p hj']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show iteratedFDeriv ℝ j G (P p)=iteratedFDeriv ℝ j F (o+P p) from
    iteratedFDeriv_comp_add_left j o (P p),e]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) barrierFixedLinearInput_norm)

theorem barrierFixedMap_sub (a : ℝ×ℝ) (F G : PhysicalSheetInput→PhysicalSheetInput) :
    barrierFixedMap a F-barrierFixedMap a G=barrierFixedMap a (F-G) := by
  funext p
  change barrierFixedLinearOutput (F (barrierFixedInput a p))-
    barrierFixedLinearOutput (G (barrierFixedInput a p)) =
      barrierFixedLinearOutput (F (barrierFixedInput a p)-G (barrierFixedInput a p))
  rw [map_sub]

theorem barrierFixedMap_literal_reference (k : ℕ) (δ ε η : ℝ) (a : ℝ×ℝ) :
    barrierFixedMap a (physicalSheetMap (physicalReferenceFamily k δ ε η)) =
      referenceRealLift k δ a.2 ε η a.1 := rfl

theorem reference_barrier_axis_constants (k : ℕ) (δ ν ε η μ θ : ℝ) :
    movingBarrierMultiplier (referenceRealLift k δ ν ε η μ) θ=4*(k:ℝ)+1 ∧
    movingBarrierForcing (referenceRealLift k δ ν ε η μ) θ=0 := by
  let F := referenceRealLift k δ ν ε η μ
  let p : BarrierRealState := (0,θ,0)
  have eqn := referenceRealLift_fderiv k δ ν ε η μ p
  refine ⟨?_,?_⟩
  · unfold movingBarrierMultiplier
    change (fderiv ℝ F p barrierHorizontalUnit).1=_
    change fderiv ℝ F p=_ at eqn
    rw [eqn]
    change (4*(k:ℝ)+1)*1=_
    ring
  · have hv : HasDerivAt (fun x : ℝ => (x,θ,0)) barrierHorizontalUnit 0 :=
      (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 θ).prodMk (hasDerivAt_const 0 (0:ℝ)))
    have h := barrierHeightRead.hasFDerivAt.comp_hasDerivAt 0
      ((((referenceRealLift_contDiff k δ ν ε η μ).differentiable (by norm_num)) p).hasFDerivAt.comp_hasDerivAt 0 hv)
    let a := 2*Real.pi
    have hx : HasDerivAt (fun y : ℝ => a*y) a 0 := by simpa using (hasDerivAt_id 0).const_mul a
    have hcos : HasDerivAt (fun y : ℝ => Real.cos (a*y)) 0 0 := by
      simpa [a] using hx.cos
    have h0 : HasDerivAt (fun y : ℝ => 0-ε*radial 0+ε*(η*(1-Real.cos (a*y))-μ)) 0 0 := by
      simpa only [sub_zero,mul_zero,add_zero] using
        (((((hasDerivAt_const 0 (1:ℝ)).sub hcos).const_mul η).sub_const μ).const_mul ε).const_add (0-ε*radial 0)
    change HasDerivAt (fun y : ℝ => 0-ε*radial 0+ε*(η*(1-Real.cos (a*y))-μ))
      (movingBarrierForcing F θ) 0 at h
    exact h.unique h0

theorem barrierFixedMap_axis_jet_budgets (F R : PhysicalSheetInput→PhysicalSheetInput)
    (hF : ContDiff ℝ 3 F) (hR : ContDiff ℝ 2 R) (a : ℝ×ℝ) (e M : ℝ)
    (hNear : ∀ θ (j : ℕ), j ≤ 2 →
      ‖iteratedFDeriv ℝ j (F-R) (barrierFixedInput a (barrierAxisPoint θ))‖ ≤ e)
    (hSize : ∀ θ (j : ℕ), 2 ≤ j → j ≤ 3 →
      ‖iteratedFDeriv ℝ j F (barrierFixedInput a (barrierAxisPoint θ))‖ ≤ M) :
    let f := barrierFixedMap a F
    let ref := barrierFixedMap a R
    (∀ θ, ‖fderiv ℝ f (barrierAxisPoint θ)-fderiv ℝ ref (barrierAxisPoint θ)‖≤e) ∧
    (∀ θ, ‖sheetSecond f (barrierAxisPoint θ)-sheetSecond ref (barrierAxisPoint θ)‖≤e) ∧
    (∀ θ, ‖sheetSecond f (barrierAxisPoint θ)‖≤M) ∧
    (∀ θ, ‖fderiv ℝ (sheetSecond f) (barrierAxisPoint θ)‖≤M) := by
  dsimp only
  let f := barrierFixedMap a F
  let ref := barrierFixedMap a R
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hf₂ := barrierFixedMap_contDiff a hF₂
  have hr₂ := barrierFixedMap_contDiff a hR
  have hE (θ : ℝ) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (f-ref) (barrierAxisPoint θ)‖≤e := by
    change ‖iteratedFDeriv ℝ j (barrierFixedMap a F-barrierFixedMap a R) (barrierAxisPoint θ)‖≤e
    rw [barrierFixedMap_sub]
    exact (barrierFixedMap_jet_bound_at (hF₂.sub hR) a (barrierAxisPoint θ) j hj).trans (hNear θ j hj)
  refine ⟨fun θ => ?_,fun θ => ?_,fun θ => ?_,fun θ => ?_⟩
  · have h := hE θ 1 (by decide)
    rwa [norm_iteratedFDeriv_one,fderiv_sub (hf₂.differentiable (by norm_num) _)
      (hr₂.differentiable (by norm_num) _)] at h
  · have h := hE θ 2 (by decide)
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    change ‖sheetSecond (f-ref) (barrierAxisPoint θ)‖≤e at h
    rwa [chart_second_sub hf₂ hr₂] at h
  · have h := (barrierFixedMap_jet_bound_at hF a (barrierAxisPoint θ) 2 (by decide)).trans
      (hSize θ 2 (by decide) (by decide))
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  · have h := (barrierFixedMap_jet_bound_at hF a (barrierAxisPoint θ) 3 (by decide)).trans
      (hSize θ 3 (by decide) (by decide))
    rwa [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h

#print axioms reference_barrier_axis_constants
#print axioms barrierFixedMap_jet_bound_at
#print axioms barrierFixedMap_axis_jet_budgets

end
end BasinCrisis
