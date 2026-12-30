import Witness.LanfordBulkCell150Complete
import Witness.LanfordPhysicalShellEdges

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- A first bulk exclusion joins the two edge results in the same
physical shape. This cell ends at the inherited edge's left endpoint. -/
theorem exists_lanford_physical_shell_edges_with_last_cell :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧ A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((89:ℝ)/1000) ∪ Icc ((41290944:ℝ)/10^8) ((413:ℝ)/1000)),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  have hHigh : (413:ℝ)/1000≤lanfordDepth32High := by norm_num [lanfordDepth32High]
  have hSub : Icc ((41290944:ℝ)/10^8) ((413:ℝ)/1000)⊆Ioc (0:ℝ) lanfordDepth32High :=
    fun s hs => ⟨(by norm_num : (0:ℝ)<41290944/10^8).trans_le hs.1,hs.2.trans hHigh⟩
  apply exists_lanford_physical_shell_edges_with_cover isCompact_Icc hSub
  intro z hz
  refine ⟨_,_,_,_,_,24,LanfordGrid.BulkCell150.replay,?_⟩
  rw [LanfordGrid.BulkCell150.interval_eq]
  exact ⟨hz.1,hz.2.trans_eq (by norm_num)⟩

#print axioms exists_lanford_physical_shell_edges_with_last_cell

end
end FeigenbaumTangency
