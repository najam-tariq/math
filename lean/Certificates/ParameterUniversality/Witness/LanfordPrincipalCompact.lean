import Witness.LanfordPrincipalJet
import Witness.LanfordCompactDominance

namespace FeigenbaumTangency
open Set
noncomputable section

theorem oldRealLowerProjection_norm_le (z : CompletedOldRealJets 4) :
    ‖oldRealLowerProjection z‖≤‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro j
  exact norm_le_pi_norm (z : OldRealFullJets 4) j.castSucc

/-- A genuine compact perturbation decomposition on the
normalized even fourth-jet space. The noncompact piece
reconstructs only the leading fourth-derivative term and
has operator bound at most 3/5. -/
theorem LanfordBranchSetup.realJetLinearReturn_contract_plus_compact
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν) :
    ∃ Q K : CompletedOldRealJets 4 →L[ℝ] CompletedOldRealJets 4,
      (∀ x, B.realJetLinearReturn 4 x=Q x+K x) ∧
      (∀ x, ‖Q x‖≤((3:ℝ)/5)*‖x‖) ∧
      IsCompactOperator (K : CompletedOldRealJets 4 → CompletedOldRealJets 4) ∧
      ∃ C≥0, ∀ x, ‖K x‖≤C*‖oldRealLowerProjection x‖ := by
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  let q := realPrincipalOnDirections B.branch.smoothF B.chart.evenF
  let k := A-q
  have hQ (f : oldSmoothEvenDirections) : ‖oldRealJetDense 4 (q f)‖≤((3:ℝ)/5)*‖oldRealJetDense 4 f‖ :=
    B.real_principal_on_jets_bound H f
  obtain ⟨C,hC,hK⟩ := B.real_principal_remainder_weak_bound H
  have hk' (f : oldSmoothEvenDirections) : ‖oldRealJetDense 4 (k f)‖≤C*‖oldRealJetDense 4 f‖ :=
    (hK f).trans (mul_le_mul_of_nonneg_left (oldRealLowerProjection_norm_le _) hC)
  let Q := extendOldRealJetLinear q 4 ⟨((3:ℝ)/5),hQ⟩
  let K := extendOldRealJetLinear k 4 ⟨C,hk'⟩
  have hQe (f : oldSmoothEvenDirections) : Q (oldRealJetDense 4 f)=oldRealJetDense 4 (q f) :=
    extendOldRealJetLinear_apply_jet _ _ _ _
  have hKe (f : oldSmoothEvenDirections) : K (oldRealJetDense 4 f)=oldRealJetDense 4 (k f) :=
    extendOldRealJetLinear_apply_jet _ _ _ _
  have hSplit (x : CompletedOldRealJets 4) : B.realJetLinearReturn 4 x=Q x+K x := by
    refine (oldRealJetDense_denseRange 4).induction_on
      (p:=fun z => B.realJetLinearReturn 4 z=Q z+K z) x ?_ ?_
    · have hClosed : IsClosed {z : CompletedOldRealJets 4 |
          (B.realJetLinearReturn 4 z:OldRealFullJets 4)=(Q z:OldRealFullJets 4)+(K z:OldRealFullJets 4)} :=
        isClosed_eq (continuous_subtype_val.comp (B.realJetLinearReturn 4).continuous)
          ((continuous_subtype_val.comp Q.continuous).add (continuous_subtype_val.comp K.continuous))
      convert hClosed using 1
      ext z
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    · intro f
      rw [B.realJetLinearReturn_dense,hQe,hKe,←map_add]
      congr 1
      change A f=q f+(A f-q f)
      abel
  have hContract (x : CompletedOldRealJets 4) : ‖Q x‖≤((3:ℝ)/5)*‖x‖ := by
    refine (oldRealJetDense_denseRange 4).induction_on
      (p:=fun z => ‖Q z‖≤((3:ℝ)/5)*‖z‖) x ?_ ?_
    · exact isClosed_le Q.continuous.norm (continuous_const.mul continuous_norm)
    · intro f
      rw [hQe]
      exact hQ f
  have hDom (x : CompletedOldRealJets 4) : ‖K x‖≤C*‖oldRealLowerProjection x‖ := by
    refine (oldRealJetDense_denseRange 4).induction_on
      (p:=fun z => ‖K z‖≤C*‖oldRealLowerProjection z‖) x ?_ ?_
    · exact isClosed_le K.continuous.norm (continuous_const.mul oldRealLowerProjection.continuous.norm)
    · intro f
      rw [hKe]
      exact hK f
  have hCompact : IsCompactOperator (K : CompletedOldRealJets 4 → CompletedOldRealJets 4) :=
    @isCompactOperator_of_compact_norm_control (CompletedOldRealJets 4)
      (CompletedOldRealJets 4) OldRealJetTuple
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      (by exact completedOldRealJets_completeSpace 4) inferInstance inferInstance
      K oldRealLowerProjection oldRealLowerProjection_isCompactOperator C hDom
  exact ⟨Q,K,hSplit,hContract,hCompact,C,hC,hDom⟩

#print axioms LanfordBranchSetup.realJetLinearReturn_contract_plus_compact
end
end FeigenbaumTangency
