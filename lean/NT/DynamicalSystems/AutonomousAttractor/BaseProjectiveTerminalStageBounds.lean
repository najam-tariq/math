import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalOverlapStage
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthSplitInterior

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- The summed ratio and a bound for all whole recovery tails buy
the tenth budget for both strip legs at any finite stage. -/
theorem terminalStage_pair_budget {ι : Type*} [Fintype ι]
    (size horizon : ι→ℕ) (n : ℕ)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (htail : 60*(∑ i,(size i+2)) ≤ n) :
    10*(2*(∑ i,(n/(horizon i+1)+1)*(size i+2))) ≤ n := by
  let C (i : ι) : ℕ := (n/(horizon i+1)+1)*(size i+2)
  let R (i : ι) : ℝ := ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)
  have hterm (i : ι) : (C i:ℝ) ≤ (n:ℝ)*R i+((size i+2:ℕ):ℝ) := by
    have hp : 0 < ((horizon i+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos (horizon i)
    have hh : (((n/(horizon i+1)):ℕ):ℝ) ≤ (n:ℝ)/((horizon i+1:ℕ):ℝ) := by
      apply (le_div_iff₀ hp).mpr
      exact_mod_cast Nat.div_mul_le_self n (horizon i+1)
    have hcast : (C i:ℝ)=((((n/(horizon i+1)):ℕ):ℝ)+1)*((size i+2:ℕ):ℝ) := by
      unfold C
      push_cast
      rfl
    rw [hcast]
    calc
      _ ≤ ((n:ℝ)/((horizon i+1:ℕ):ℝ)+1)*((size i+2:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add hh le_rfl) (Nat.cast_nonneg _)
      _ = _ := by unfold R; ring
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hSum
  have hT : (∑ i, ((size i+2:ℕ):ℝ)) ≤ (n:ℝ)/60 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<60)).mpr
    rw [mul_comm,←Nat.cast_sum]
    exact_mod_cast htail
  have hRat : (∑ i,R i)≤1/30 := hratio
  have hBad : (∑ i, (C i:ℝ)) ≤ (n:ℝ)/20 := by
    have hh := mul_le_mul_of_nonneg_left hRat (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    linarith only [hSum,hh,hT]
  have hfinal : (10:ℝ)*(2*(∑ i, (C i:ℝ))) ≤ (n:ℝ) := by linarith only [hBad]
  exact_mod_cast hfinal

/-- The same ratios pay for either direction's terminal suffix
budget. No constant upper bound on the number of marks is needed. -/
theorem TerminalSeedOrbit.suffix_budget_of_ratio_bound {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    {b : ℝ} {p : Parameter} {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ} {z : Torus} {inv : Bool}
    (ho : TerminalSeedOrbit b p level size horizon split next z inv)
    (hs : TerminalSeedScheme b p level size horizon parent split next)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30) :
    let t := thirdLegEnd next inv
    ∀ k ≤ t, 10*badSteps k (fun j => itineraryGood b p z inv (t-k+j)) ≤ k := by
  let R := excursionRecovery size (itineraryOffset inv)
  let c (i : ι) : ℝ := ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)
  have hR (i : ι) : R i ≤ size i+2 := by unfold R excursionRecovery; cases inv <;> simp [itineraryOffset]
  have hp (i : ι) : 0 < ((horizon i+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos (horizon i)
  have hn (i : ι) : 0 ≤ c i := by unfold c; positivity
  have hPair (i : ι) : 2*R i ≤ horizon i+1 := by
    have hu : c i ≤ ∑ j,c j := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    have ha : c i ≤ 1/30 := hu.trans hratio
    have hb := (div_le_iff₀ (hp i)).mp ha
    have hc : ((R i:ℝ)) ≤ ((size i+2:ℕ):ℝ) := by exact_mod_cast hR i
    have hh : (2:ℝ)*(R i:ℝ) ≤ ((horizon i+1:ℕ):ℝ) := by
      change ((size i+2:ℕ):ℝ) ≤ 1/30*((horizon i+1:ℕ):ℝ) at hb
      linarith only [hb,hc,hp i]
    exact_mod_cast hh
  have hSum : (∑ i, (R i:ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30 := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans hratio
    exact div_le_div_of_nonneg_right (by exact_mod_cast hR i) (hp i).le
  exact ho.suffix_budget hs hPair hSum

/-- On the actual next overlap, the finite-family budget alone
gives the two exponential fiber widths. -/
theorem TerminalOverlapStage.strip_widths {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ}
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (htail : 60*(∑ i,(size i+2)) ≤ next) (hn : 0 < next) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    TerminalOverlapStage b p level size horizon previous parent split next →
    stripFiberWidthLE (criticalForwardStrip b p parent next) ((b⁻¹)^(next/2)/2) ∧
    stripFiberWidthLE (criticalBackwardStrip b p parent next) ((b⁻¹)^(next/2)/2) := by
  dsimp only
  intro hs
  apply criticalStrips_exponential_fiber_width b α τ hb parent hn
    (terminalStage_pair_budget size horizon next hratio htail)
  · intro z hz
    exact (hs.leg false z hz).badCount_le_uniform
  · intro z hz
    exact (hs.leg true z hz).badCount_le_uniform

#print axioms terminalStage_pair_budget
#print axioms TerminalSeedOrbit.suffix_budget_of_ratio_bound
#print axioms TerminalOverlapStage.strip_widths

end
end AutonomousStrange.BaseProjective
