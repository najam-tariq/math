import Witness.LanfordMidShellNarrow
import Witness.LanfordMidShellDir27
import Witness.LanfordMidShellDir28
import Witness.LanfordMidShellDir29
import Witness.LanfordMidShellDir30
import Witness.LanfordMidShellDir31

namespace FeigenbaumTangency.LanfordGrid.MidShellPoint

open scoped Topology
open Filter

theorem narrow_late_bounds :
    ∀ j < 16, 11 ≤ j → (tube j).Guards ∧ ∀ k < 16, (tube j).columnSize k≤6*unit := by
  intro j hj hLo
  interval_cases j
  · exact ⟨MidShellDir27.testTube_guards,MidShellDir27.testTube_columns⟩
  · exact ⟨MidShellDir28.testTube_guards,MidShellDir28.testTube_columns⟩
  · exact ⟨MidShellDir29.testTube_guards,MidShellDir29.testTube_columns⟩
  · exact ⟨MidShellDir30.testTube_guards,MidShellDir30.testTube_columns⟩
  · exact ⟨MidShellDir31.testTube_guards,MidShellDir31.testTube_columns⟩

/-- The narrowed midpoint interval excludes the raw period on both
signed branches of an actual physical multiplier family. -/
theorem narrow_mid_shell_physical_exclusion :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Set.Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordMidShellNarrowInterval,
          let p := physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)
          p∈Set.Ioo 0 1 ∧ ¬ Function.IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical :=
  exists_lanford_narrow_mid_shell_physical_exclusion narrow_late_bounds

#print axioms narrow_late_bounds
#print axioms narrow_mid_shell_physical_exclusion

end FeigenbaumTangency.LanfordGrid.MidShellPoint
