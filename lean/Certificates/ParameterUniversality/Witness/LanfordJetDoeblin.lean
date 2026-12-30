import Witness.LanfordCompletedRealJets

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section

def oldRealLowerProjection : CompletedOldRealJets 4 →L[ℝ] OldRealJetTuple :=
  (ContinuousLinearMap.pi (fun j : Fin 4 =>
    (ContinuousLinearMap.proj (R:=ℝ) j.castSucc : OldRealFullJets 4 →L[ℝ] _))).comp
      (completedOldRealJetSubmodule 4).subtypeL

@[simp] theorem oldRealLowerProjection_apply_jet (f : oldSmoothEvenDirections) :
    oldRealLowerProjection (oldRealJetDense 4 f)=oldRealJetTuple f.val f.property.1 := rfl

private def weakJetsFromStrongBall (r : ℝ≥0) : Set OldRealJetTuple :=
  {z | ∃ h : ℝ→ℝ, ∃ hh : ContDiff ℝ shapeSmoothOrder h,
    FiniteJetBound 4 h (Icc (-1:ℝ) 1) (r:ℝ) ∧ z=oldRealJetTuple h hh}

/-- The lower-jet projection is compact on the completed
strong space. Density extends the Arzelà--Ascoli bound
from ordinary smooth directions to every completed jet. -/
theorem oldRealLowerProjection_isCompactOperator :
    IsCompactOperator (oldRealLowerProjection : CompletedOldRealJets 4 → OldRealJetTuple) := by
  let K := closure (weakJetsFromStrongBall 2)
  have hK : IsCompact K := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(old_real_lower_jets_totallyBounded 2).closure,isClosed_closure.isComplete⟩
  have hDense (x : CompletedOldRealJets 4) : oldRealLowerProjection x∈K ∨ (2:ℝ)≤‖x‖ := by
    refine (oldRealJetDense_denseRange 4).induction_on
      (p:=fun z => oldRealLowerProjection z∈K ∨ (2:ℝ)≤‖z‖) x ?_ ?_
    · exact (isClosed_closure.preimage oldRealLowerProjection.continuous).union
        (isClosed_le continuous_const continuous_norm)
    · intro f
      by_cases h : (2:ℝ)≤‖oldRealJetDense 4 f‖
      · exact Or.inr h
      · left
        rw [oldRealLowerProjection_apply_jet]
        apply subset_closure
        refine ⟨f.val,f.property.1,?_,rfl⟩
        exact (oldRealFullJet_norm_iff 4 f.val f.property.1 (by norm_num)).mp (lt_of_not_ge h).le
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact
    (oldRealLowerProjection : CompletedOldRealJets 4 → OldRealJetTuple)).mpr
  refine ⟨Metric.closedBall 0 1,Metric.closedBall_mem_nhds _ one_pos,K,hK,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hn : ‖x‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  exact (hDense x).resolve_right (by linarith only [hn])

private theorem oldRealLowerProjection_norm_bound (f : oldSmoothEvenDirections) :
    FiniteJetBound 3 f.val (Icc (-1:ℝ) 1) ‖oldRealLowerProjection (oldRealJetDense 4 f)‖ := by
  rw [oldRealLowerProjection_apply_jet]
  exact (oldRealFullJet_norm_iff 3 f.val f.property.1 (norm_nonneg _)).mp le_rfl

theorem LanfordBranchSetup.real_scale_ne_zero {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ}
    {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q) : F 1≠0 := by
  rw [B.branch.right_endpoint]
  exact neg_ne_zero.mpr B.branch.scale_pos.ne'

theorem LanfordBranchSetup.real_tangent_inner_maps {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ}
    {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q) :
    MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
    MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  have hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
    intro x hx
    apply abs_le.mp
    rw [B.branch.right_endpoint,abs_mul,abs_neg,abs_of_pos B.branch.scale_pos]
    exact (mul_le_of_le_one_right B.branch.scale_pos.le (abs_le.mpr hx)).trans B.branch.scale_lt_one.le
  refine ⟨hU,?_⟩
  intro x hx
  have h := B.chart.old_mapsTo (hU hx)
  exact ⟨by linarith only [h.1,B.branch.scale_lt_one],h.2⟩

def LanfordBranchSetup.realJetLinearReturn {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ}
    {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q) (n : ℕ) :
    CompletedOldRealJets n →L[ℝ] CompletedOldRealJets n :=
  completedNormalizedRealTangent B.branch.smoothF B.chart.evenF B.branch.critical_value
    B.real_scale_ne_zero B.real_tangent_inner_maps.1 B.real_tangent_inner_maps.2 n

theorem LanfordBranchSetup.realJetLinearReturn_dense {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ}
    {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q) (n : ℕ) (f : oldSmoothEvenDirections) :
    B.realJetLinearReturn n (oldRealJetDense n f) =
      oldRealJetDense n (normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero f) :=
  completedNormalizedRealTangent_apply_jet _ _ _ _ B.real_tangent_inner_maps.1
    B.real_tangent_inner_maps.2 n f

/-- The checked strong/weak bound now holds on the complete
normalized even fourth-jet space, with compact weak projection. -/
theorem LanfordBranchSetup.realJetLinearReturn_strong_weak {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (H : LanfordCoefficientEnclosure u ν) :
    ∃ C≥0, ∀ z : CompletedOldRealJets 4, ‖B.realJetLinearReturn 4 z‖ ≤
      ((3:ℝ)/5)*‖z‖+C*‖oldRealLowerProjection z‖ := by
  obtain ⟨M,hM,hLow⟩ := normalizedRealReturnTangent_jetBound F B.branch.smoothF
    B.real_tangent_inner_maps.1 B.real_tangent_inner_maps.2 3
  obtain ⟨C,hC,hHigh⟩ := B.normalized_return_fourth_order_estimate H
  have hSum : 0≤M+C := by linarith only [hM,hC]
  refine ⟨M+C,hSum,fun z => ?_⟩
  refine (oldRealJetDense_denseRange 4).induction_on
    (p:=fun x => ‖B.realJetLinearReturn 4 x‖ ≤ ((3:ℝ)/5)*‖x‖+(M+C)*‖oldRealLowerProjection x‖)
    z ?_ ?_
  · exact isClosed_le (B.realJetLinearReturn 4).continuous.norm
      ((continuous_const.mul continuous_norm).add
        (continuous_const.mul oldRealLowerProjection.continuous.norm))
  · intro f
    rw [B.realJetLinearReturn_dense]
    let g := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero f
    let E := ‖oldRealLowerProjection (oldRealJetDense 4 f)‖
    let D := ‖oldRealJetDense 4 f‖
    have hE : 0≤E := norm_nonneg _
    have hD : 0≤D := norm_nonneg _
    have hOld := oldRealLowerProjection_norm_bound f
    have hFull : FiniteJetBound 4 f.val (Icc (-1:ℝ) 1) D :=
      (oldRealFullJet_norm_iff 4 f.val f.property.1 hD).mp le_rfl
    have hM' : 0≤M*E := mul_nonneg (by linarith only [hM]) hE
    have hC' : 0≤C*E := mul_nonneg hC hE
    change ‖oldRealFullJet 4 g.val g.property.1‖ ≤ ((3:ℝ)/5)*D+(M+C)*E
    apply (oldRealFullJet_norm_iff _ _ _ (by positivity)).mpr
    intro j hj x hx
    by_cases h : j≤3
    · have hB := hLow _ f.property.1 E hE hOld j h x hx
      change |iteratedDeriv j ((normalizedRealReturnTangent F) f.val) x|≤_
      linarith only [hB,hC',hD]
    · have h4 : j=4 := by omega
      rw [h4]
      have hh := hHigh _ f.property.1 E hE D hD hOld (hFull 4 le_rfl) x hx
      change |iteratedDeriv 4 ((normalizedRealReturnTangent F) f.val) x|≤_
      linarith only [hh,hM']

#print axioms oldRealLowerProjection_isCompactOperator
#print axioms LanfordBranchSetup.realJetLinearReturn_strong_weak

end
end FeigenbaumTangency
