import Witness.LanfordSignedScaledComparison

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- Forget the top fourth derivative without leaving the completed
third-jet subspace. -/
def oldJetDrop43 : CompletedOldRealJets 4 →L[ℝ] CompletedOldRealJets 3 :=
  (oldRealLowerProjection : CompletedOldRealJets 4 →L[ℝ] OldRealFullJets 3).codRestrict
    (completedOldRealJetSubmodule 3) (by
      intro z
      refine (oldRealJetDense_denseRange 4).induction_on
        (p:=fun x => oldRealLowerProjection x ∈ completedOldRealJetSubmodule 3) z ?_ ?_
      · exact (LinearMap.range (oldRealFullJetLinear 3)).isClosed_topologicalClosure.preimage
          oldRealLowerProjection.continuous
      · intro h
        change oldRealFullJetLinear 3 h∈completedOldRealJetSubmodule 3
        exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))

theorem oldJetDrop43_dense (h : oldSmoothEvenDirections) :
    oldJetDrop43 (oldRealJetDense 4 h)=oldRealJetDense 3 h := by
  apply Subtype.ext
  rfl

theorem oldJetDrop43_norm_le (x : CompletedOldRealJets 4) : ‖oldJetDrop43 x‖≤‖x‖ :=
  oldRealLowerProjection_norm_le x

/-- Both completed linearized operators agree after dropping the top
derivative. This is an equality on the whole completed fourth space. -/
theorem LanfordBranchSetup.real_return_drop43_intertwines
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (x : CompletedOldRealJets 4) :
    oldJetDrop43 (B.realJetLinearReturn 4 x)=B.realJetLinearReturn 3 (oldJetDrop43 x) := by
  refine (oldRealJetDense_denseRange 4).induction_on
    (p:=fun z => oldJetDrop43 (B.realJetLinearReturn 4 z)=B.realJetLinearReturn 3 (oldJetDrop43 z))
    x ?_ ?_
  · exact isClosed_eq (oldJetDrop43.continuous.comp (B.realJetLinearReturn 4).continuous)
      ((B.realJetLinearReturn 3).continuous.comp oldJetDrop43.continuous)
  · intro h
    rw [B.realJetLinearReturn_dense,oldJetDrop43_dense,oldJetDrop43_dense,B.realJetLinearReturn_dense]

theorem LanfordBranchSetup.real_return_drop43_iterates
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (n : ℕ) (x : CompletedOldRealJets 4) :
    oldJetDrop43 (((B.realJetLinearReturn 4)^[n]) x) =
      ((B.realJetLinearReturn 3)^[n]) (oldJetDrop43 x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',B.real_return_drop43_intertwines,ih]

/-- Transfer the rank-one limit from the fourth jets to third-jet
orbits whose initial vector comes from the fourth jets. -/
theorem LanfordBranchSetup.real_scaled_third_tangent_limit
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (L : CompletedOldRealJets 4→L[ℝ] ℝ)
    (v : CompletedOldRealJets 4) {lam : ℝ} (hLam : (99:ℝ)/100 < lam)
    (hLv : L v=1) (hAv : B.realJetLinearReturn 4 v=lam • v)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖≤C*((99:ℝ)/100)^n*‖z‖)
    (x : CompletedOldRealJets 4) :
    Tendsto (fun n : ℕ => (lam^n)⁻¹ • ((B.realJetLinearReturn 3)^[n]) (oldJetDrop43 x))
      atTop (𝓝 (L x • oldJetDrop43 v)) := by
  obtain ⟨C,hC⟩ := hPow
  have hT := @normalized_iterate_tendsto_rankOne (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4) L v lam (by linarith only [hLam]) hLv hAv
    C (99/100) (by norm_num) hLam hC x
  have hOut := (oldJetDrop43.continuous.tendsto (L x • v)).comp hT
  have hEq : (fun n : ℕ => oldJetDrop43 ((lam^n)⁻¹ • ((B.realJetLinearReturn 4)^[n]) x)) =
      fun n => (lam^n)⁻¹ • ((B.realJetLinearReturn 3)^[n]) (oldJetDrop43 x) := by
    funext n
    rw [oldJetDrop43.map_smul,B.real_return_drop43_iterates]
  change Tendsto (fun n : ℕ => oldJetDrop43 ((lam^n)⁻¹ • ((B.realJetLinearReturn 4)^[n]) x))
    atTop (𝓝 (oldJetDrop43 (L x • v))) at hOut
  rwa [hEq,oldJetDrop43.map_smul] at hOut

#print axioms oldJetDrop43_dense
#print axioms LanfordBranchSetup.real_return_drop43_intertwines
#print axioms LanfordBranchSetup.real_scaled_third_tangent_limit
end
end FeigenbaumTangency
