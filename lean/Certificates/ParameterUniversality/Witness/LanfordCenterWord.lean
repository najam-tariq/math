import Witness.CriticalWord
import Witness.LanfordOldBranchContinuation

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

theorem actual_reads_word {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c) :
    ∀ᶠ n in atTop, ∀ b∈lanfordTrialBracket, 0<G (signedTime g c n b) 0 →
      ReadsWord (G (signedTime g c n b)) 0 (n+32) := by
  obtain ⟨M,hM,hBudget⟩ := D.local_jets
  obtain ⟨_,_,hctl⟩ := old_branch_estimates g hp hn hc D
  have hchain := (g.actual_return_jets_with_itinerary hp hn hc D.width_pos
    (u:=13/100) (v:=5/12) (by norm_num) (by norm_num) le_rfl
    (old_branch_itinerary g hp hn) D.match_local hM hBudget D.local_tip).2 D.local_itinerary
  have hsub : lanfordTrialBracket⊆longBand := Icc_subset_Icc
    (by norm_num [lanfordDepth32Low]) le_rfl
  have hsub' : longBand⊆Icc (13/100:ℝ) (5/12) :=
    Icc_subset_Icc (by norm_num) (by norm_num [lanfordDepth32High])
  filter_upwards [hctl,hchain] with n htip hh b hb hp0
  exact critical_word_of_steps hp0 (hh b (hsub' (hsub hb))) (htip b (hsub hb)).1.tip

#print axioms actual_reads_word
end
end FeigenbaumTangency.LanfordFlipBox
