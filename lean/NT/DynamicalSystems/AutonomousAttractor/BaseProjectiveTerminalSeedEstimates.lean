import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalSeedScheme
import NT.DynamicalSystems.AutonomousAttractor.TerminalSuffixExcursions

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- Every final segment has the tenth budget as soon as the sum of
recovery-to-gap ratios meets the same finite-series bound. -/
theorem TerminalSeedOrbit.suffix_budget {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    {b : ℝ} {p : Parameter} {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ} {z : Torus} {inv : Bool}
    (ho : TerminalSeedOrbit b p level size horizon split next z inv)
    (hs : TerminalSeedScheme b p level size horizon parent split next)
    (hD : ∀ a, 2*excursionRecovery size (itineraryOffset inv) a ≤ horizon a+1)
    (hratio : (∑ a, (excursionRecovery size (itineraryOffset inv) a:ℝ)/
      ((horizon a+1:ℕ):ℝ)) ≤ 1/30) :
    let t := thirdLegEnd next inv
    ∀ k ≤ t, 10*badSteps k (fun j => itineraryGood b p z inv (t-k+j)) ≤ k := by
  dsimp only
  let t := thirdLegEnd next inv
  let R := excursionRecovery size (itineraryOffset inv)
  let D (a : ι) := horizon a+1
  let mark := orderedSeedMark p level z inv
  have hR (a : ι) : 0 < R a := by unfold R excursionRecovery; omega
  intro k hk
  refine terminal_suffix_family_budget mark R D (itineraryGood b p z inv) t k hk hR hD hratio
    ?_ ho.terminalGap ho.clearGood
  intro a i j hij _ hi hj
  exact markedPhase_spaced p z inv (level a) (horizon a) (hs.sameLevel a) hij hi.1 hj.1

/-- A common whole-leg count for either convention, with all
recovery tails rounded up to the forward convention. -/
theorem TerminalSeedOrbit.badCount_le_uniform {ι : Type*} [LinearOrder ι] [Fintype ι]
    {b : ℝ} {p : Parameter} {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {split next : ℕ} {z : Torus} {inv : Bool}
    (ho : TerminalSeedOrbit b p level size horizon split next z inv) :
    excursionBadCount (thirdLegEnd next inv) (itineraryGood b p z inv) ≤
      ∑ a, (next/(horizon a+1)+1)*(size a+2) := by
  have ht : thirdLegEnd next inv ≤ next := by cases inv <;> simp [thirdLegEnd]
  refine ho.badCount.trans (Finset.sum_le_sum ?_)
  intro a _
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.div_le_div_right ht) 1)
    (by cases inv <;> simp [excursionRecovery,itineraryOffset])

/-- At the time just before a clear split, any pending mark is
exactly one ordinary step from its recovery time. Its earlier good
fiber and collision obstruction put the forward precursor outside
the expanding arc. -/
theorem TerminalSeedOrbit.forward_precursor_not_expanding {ι : Type*} [LinearOrder ι] [Fintype ι]
    {b : ℝ} {p : Parameter} {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {split next : ℕ} {z : Torus} (hb : 1 < b) (hsp : 0 < split) (hn : split < next)
    (ho : TerminalSeedOrbit b p level size horizon split next z false) :
    (((baseReturn p)^[next-split-1]) z).2∉firstExpanding b := by
  classical
  let F := baseReturn p
  let t := next-1
  let k := next-split-1
  let R := excursionRecovery size (itineraryOffset false)
  let mark := orderedSeedMark p level z false
  have hkt : k+1 ≤ t := by dsimp only [k,t]; omega
  have hs : next-split=k+1 := by dsimp only [k]; omega
  have hsplit : ClearAt mark R (k+1) := hs ▸ ho.splitClear
  by_cases hk : ClearAt mark R k
  · exact firstContracting_subset_not_expanding hb (ho.clearGood k (by change k ≤ t; omega) hk)
  · unfold ClearAt at hk
    push Not at hk
    obtain ⟨a,j,hjk,hjm,hjR⟩ := hk
    have hend : j+R a=k+1 := by
      have hh := hsplit a j (by omega) hjm
      omega
    have hclear : ClearAt mark R (j+R a) := hend.symm ▸ hsplit
    have ht : j+R a ≤ t := hend.symm ▸ hkt
    obtain ⟨hlead,hbefore,hobs⟩ := ho.beforeRecovery a j hjm ht hclear
    let d := size a
    let c := j-(d-1)
    change d-1 ≤ j at hlead
    change ((F^[c]) z).2∈firstContracting b at hbefore
    have hj : j=(d-1)+c := by dsimp only [c]; omega
    have hj' : j+(d+1)=k := by
      change j+(d+1+1)=k+1 at hend
      omega
    intro hE
    apply hobs
    constructor
    · change ((F.symm^[d-1]) ((F^[j]) z)).2∈firstContracting b
      rw [hj,iterate_add_apply]
      have he : (F.symm^[d-1]) ((F^[d-1]) ((F^[c]) z))=(F^[c]) z := F.left_inv.iterate (d-1) _
      exact he.symm ▸ hbefore
    · change ((F^[d+1]) ((F^[j]) z)).2∈firstExpanding b
      rw [← iterate_add_apply,add_comm (d+1) j,hj']
      exact hE

#print axioms TerminalSeedOrbit.suffix_budget
#print axioms TerminalSeedOrbit.badCount_le_uniform
#print axioms TerminalSeedOrbit.forward_precursor_not_expanding

end
end AutonomousStrange.BaseProjective
