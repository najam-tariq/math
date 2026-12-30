import Witness.LanfordPrincipalCompact
import Witness.LanfordWeakFredholm
import Witness.LanfordRealResidualRange

namespace FeigenbaumTangency
noncomputable section

/-- Every real spectral point of the completed return
outside the leading bound is an eigenvalue. Otherwise the
residual has a two-sided bounded linear inverse. -/
theorem LanfordBranchSetup.realJetLinearReturn_eigen_or_inverse
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    {μ : ℝ} (hμ : (3:ℝ)/5 < |μ|) :
    ((∃ x : CompletedOldRealJets 4, x≠0 ∧ B.realJetLinearReturn 4 x=μ • x) ∧
      ¬ Function.Surjective (fun x : CompletedOldRealJets 4 => μ • x-B.realJetLinearReturn 4 x)) ∨
      ∃ R : CompletedOldRealJets 4→L[ℝ] CompletedOldRealJets 4,
        (∀ x, R (μ • x-B.realJetLinearReturn 4 x)=x) ∧
        (∀ x, μ • R x-B.realJetLinearReturn 4 (R x)=x) := by
  obtain ⟨Q,K,hSplit,hQ,hK,_⟩ := B.realJetLinearReturn_contract_plus_compact H
  exact @eigen_and_not_surjective_or_bounded_inverse_of_contract_plus_compact (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (by exact completedOldRealJets_completeSpace 4)
    (B.realJetLinearReturn 4) Q K hSplit hK (3/5) μ (by norm_num) hQ hμ

/-- The sign of a residual does not change its range. -/
theorem LanfordBranchSetup.realJetLinearReturn_reverse_residual_closed_range
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    {μ : ℝ} (hμ : (3:ℝ)/5 < |μ|) :
    IsClosed (Set.range (fun x : CompletedOldRealJets 4 => μ • x-B.realJetLinearReturn 4 x)) := by
  let X := CompletedOldRealJets 4
  let A : X→L[ℝ] X := B.realJetLinearReturn 4
  have hNegScale (x : X) : (-1:ℝ) • x= -x := by
    apply Subtype.ext
    change (-1:ℝ) • (x:OldRealFullJets 4)= -(x:OldRealFullJets 4)
    exact neg_one_smul ℝ (x:OldRealFullJets 4)
  have hNeg (x : X) : A (-x)= -A x := by
    have h : A ((-1:ℝ) • x)=(-1:ℝ) • A x := map_smul A (-1:ℝ) x
    rwa [hNegScale x,hNegScale (A x)] at h
  have hScaleNeg (x : X) : μ • (-x)= -(μ • x) := by
    apply Subtype.ext
    change μ • (-(x:OldRealFullJets 4))= -(μ • (x:OldRealFullJets 4))
    exact smul_neg μ (x:OldRealFullJets 4)
  have hr : Set.range (fun x : X => μ • x-A x)=Set.range (fun x : X => A x-μ • x) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨-x,?_⟩
      change A (-x)-μ • (-x)=μ • x-A x
      rw [hNeg x,hScaleNeg x]
      apply Subtype.ext
      change -(A x:OldRealFullJets 4)-(-(μ • (x:OldRealFullJets 4)))=
        μ • (x:OldRealFullJets 4)-(A x:OldRealFullJets 4)
      abel
    · rintro ⟨x,rfl⟩
      refine ⟨-x,?_⟩
      change μ • (-x)-A (-x)=A x-μ • x
      rw [hNeg x,hScaleNeg x]
      apply Subtype.ext
      change -(μ • (x:OldRealFullJets 4))-(-(A x:OldRealFullJets 4))=
        (A x:OldRealFullJets 4)-μ • (x:OldRealFullJets 4)
      abel
  exact hr ▸ B.realJetLinearReturn_residual_closed_range H hμ

/-- Outside the leading real bound it is sufficient to
show dense range: the completed residual already has
closed range and an onto residual has a bounded inverse. -/
theorem LanfordBranchSetup.realJetLinearReturn_inverse_of_dense_range
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    {μ : ℝ} (hμ : (3:ℝ)/5 < |μ|)
    (hDense : DenseRange (fun x : CompletedOldRealJets 4 => μ • x-B.realJetLinearReturn 4 x)) :
    ∃ R : CompletedOldRealJets 4→L[ℝ] CompletedOldRealJets 4,
      (∀ x, R (μ • x-B.realJetLinearReturn 4 x)=x) ∧
      (∀ x, μ • R x-B.realJetLinearReturn 4 (R x)=x) := by
  let X := CompletedOldRealJets 4
  let A : X→L[ℝ] X := B.realJetLinearReturn 4
  have hClosed := B.realJetLinearReturn_reverse_residual_closed_range H hμ
  have hs : Function.Surjective (fun x : X => μ • x-A x) := by
    intro y
    have hh := hDense y
    change y∈closure (Set.range (fun x : X => μ • x-A x)) at hh
    rwa [hClosed.closure_eq] at hh
  rcases B.realJetLinearReturn_eigen_or_inverse H hμ with h | h
  · exact (h.2 hs).elim
  · exact h

#print axioms LanfordBranchSetup.realJetLinearReturn_inverse_of_dense_range

#print axioms LanfordBranchSetup.realJetLinearReturn_eigen_or_inverse
end
end FeigenbaumTangency
