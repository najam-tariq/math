import Witness.LanfordDepth32ThroughSixteen
import Witness.LanfordDepth32RealWindow

namespace FeigenbaumTangency
open Function Set
noncomputable section
namespace LanfordGrid.Depth32

/-- The remaining forward obligations at the already frozen centers.
No terminal sign, early sign, or continuity property is assumed. -/
def RemainingChecks : Prop := ∀ p : Path, ∀ k : ℕ, 8≤k → k<24 →
  ∃ L ε, LanfordForwardStep (p.center k) (p.center (k+1))
    ((p.radius k:ℝ)/(unit:ℝ)) ((p.radius (k+1):ℝ)/(unit:ℝ)) L ε

/-- Completing the remaining numerical steps suffices for a first
endpoint zero at depth 32 on the exact seed. This concerns the trial
seed family rather than its further identification with signed time. -/
theorem lanford_depth32_crossing_of_remaining_checks (hRemaining : RemainingChecks) :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧ ∃ s∈Ioo lanfordDepth32Low lanfordDepth32High,
      let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
      lanfordRealCoeffMap (u 32) 1=0 ∧
      (∀ n<32, lanfordRealCoeffMap (u n) 1<0) ∧
      (∀ n<32, EqOn (lanfordRealCoeffMap (u (n+1)))
        (normalizedRealReturn (lanfordRealCoeffMap (u n))) (Icc (-1:ℝ) 1)) ∧
      ∀ k≤24, EqOn (lanfordRealCoeffMap (u (k+8)))
        ((normalizedRealReturn^[k]) (lanfordRealCoeffMap (u 8))) (Icc (-1:ℝ) 1) := by
  obtain ⟨Ψ,hΨ,hΨ₈,hInit⟩ := exists_lanford_deep_forward_input_eight
  let I := Icc lanfordDepth32Low lanfordDepth32High
  let Γ := fun s => (lanfordWeightedReturn^[8]) (Ψ s)
  let P := fun (k : ℕ) (s : ℝ) => (lanfordWeightedReturn^[k]) (Γ s)
  have hTube (s : ℝ) (hs : s∈I) (p : Path) (hP : p=.middle ∨ s=p.amplitude) :
      LanfordForwardTube (Γ s) p.center (fun k => (p.radius k:ℝ)/(unit:ℝ)) 24 := by
    have hA : ‖Γ s-lanfordDeepLine (trialLambda^8*lanfordDepth32Input p.amplitude)‖≤
        (p.prefixGrid:ℝ)/(unit:ℝ) := by
      rw [p.prefixGrid_cast]
      rcases hP with rfl | hEq
      · rw [if_pos rfl]
        change ‖Γ s-lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid)‖≤_
        have ht := norm_sub_le_norm_sub_add_norm_sub (Γ s)
          (lanfordDeepLine (trialLambda^8*lanfordDepth32Input s))
          (lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid))
        linarith only [ht,lanford_deep_step_eight_midpoint_line s hs,(hInit s hs).1]
      · rw [←hEq]
        exact (hInit s hs).1.trans (by split <;> norm_num)
    refine ⟨p.seed_error hA,fun k hk => ?_⟩
    by_cases h : k<8
    · obtain ⟨n,hn⟩ := p.checked_until_eight k h
      exact ⟨6,10*((Point.value n (p.row k)).radius:ℝ)/(unit:ℝ),hn.sound⟩
    · exact hRemaining p k (Nat.le_of_not_gt h) hk
  have hCont (n : ℕ) (hn : n≤24) : ContinuousOn (P n) I := by
    induction n with
    | zero => exact hΨ₈
    | succ n ih =>
      intro t ht
      have hn' := Nat.lt_of_succ_le hn
      have hC := (lanfordWeightedReturn_hasStrictFDerivAt_forward
        ((hTube t ht .middle (Or.inl rfl)).domain n hn')).continuousAt
      have hcc : ContinuousWithinAt (lanfordWeightedReturn ∘ P n) I t :=
        ContinuousAt.comp_continuousWithinAt (f:=P n) (x:=t) hC (ih hn'.le t ht)
      simpa only [P,Function.comp_def,Function.iterate_succ_apply'] using hcc
  let F := fun s => lanfordRealCoeffMap (P 24 s) 1
  have hCF : ContinuousOn F I := by
    have hc : Continuous (fun u : WienerCoeffs => lanfordRealCoeffMap u 1) := by
      simp only [lanfordRealCoeffMap_endpoint]
      exact continuous_const.sub ((wienerCoeffCLM 0).continuous.div_const 10)
    exact hc.continuousOn.comp (hCont 24 le_rfl) (mapsTo_univ _ _)
  have hle : lanfordDepth32Low≤lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hL : F lanfordDepth32Low<0 :=
    (left_terminal_endpoint ((hTube _ (left_mem_Icc.mpr hle) .left (Or.inr rfl)).error 24 le_rfl)).trans_lt
      (by norm_num)
  have hR : 0<F lanfordDepth32High :=
    (by norm_num : (0:ℝ)<(1:ℝ)/10^8).trans_le
      (right_terminal_endpoint ((hTube _ (right_mem_Icc.mpr hle) .right (Or.inr rfl)).error 24 le_rfl))
  obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc hle hCF
    (show (0:ℝ)∈Icc (F lanfordDepth32Low) (F lanfordDepth32High) from ⟨hL.le,hR.le⟩)
  have hsI : s∈Ioo lanfordDepth32Low lanfordDepth32High := by
    refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact hL.ne hs0
    · rintro rfl
      exact hR.ne hs0.symm
  let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
  have hu (k : ℕ) : u (k+8)=P k s := by simp only [u,P,Γ,Function.iterate_add_apply]
  refine ⟨Ψ,hΨ,s,hsI,?_,?_,?_,?_⟩
  · change lanfordRealCoeffMap (u 32) 1=0
    rw [show u 32=P 24 s from hu 24]
    exact hs0
  · intro n hn
    by_cases hn' : n≤8
    · exact ((hInit s hs).2.1 n hn').trans_lt (by norm_num)
    · have hn₈ : n-8<24 := by omega
      change lanfordRealCoeffMap (u n) 1<0
      rw [show n=n-8+8 by omega,hu]
      exact (midpoint_earlier_endpoint hn₈ ((hTube s hs .middle (Or.inl rfl)).error (n-8) hn₈.le)).trans_lt
        (by norm_num)
  · intro n hn
    by_cases hn' : n<8
    · exact (hInit s hs).2.2 n hn'
    · have hn₈ : n-8<24 := by omega
      have hD := (hTube s hs .middle (Or.inl rfl)).domain (n-8) hn₈
      have huD : LanfordForwardDomain (lanfordUnweight (u n)) := by
        rw [show n=n-8+8 by omega,hu]
        exact hD
      intro x hx
      change lanfordRealCoeffMap (u (n+1)) x=normalizedRealReturn (lanfordRealCoeffMap (u n)) x
      simpa only [u,Function.iterate_succ_apply'] using
        lanfordWeightedReturn_real_intertwines_forward huD (abs_le.mpr hx)

  · have hi (k : ℕ) (hk : k≤24) :
        EqOn (lanfordRealCoeffMap (P k s))
          ((normalizedRealReturn^[k]) (lanfordRealCoeffMap (P 0 s))) (Icc (-1:ℝ) 1) := by
      induction k with
      | zero => exact fun x _ => rfl
      | succ k ih =>
        have hk' := Nat.lt_of_succ_le hk
        have hT := hTube s hs .middle (Or.inl rfl)
        have hW := midpoint_real_window hk' (hT.error k hk'.le)
        have hD := hT.domain k hk'
        intro x hx
        have hR := lanfordWeightedReturn_real_intertwines_forward hD (abs_le.mpr hx)
        have hEq := normalizedRealReturn_congr_on_old (ih hk'.le) hW.1 hW.2 hx
        simpa only [P,Function.iterate_succ_apply'] using hR.trans hEq
    intro k hk
    have h := hi k hk
    change EqOn (lanfordRealCoeffMap (u (k+8)))
      ((normalizedRealReturn^[k]) (lanfordRealCoeffMap (u 8))) _
    rw [hu]
    exact h

#print axioms lanford_depth32_crossing_of_remaining_checks

end LanfordGrid.Depth32
end
end FeigenbaumTangency
