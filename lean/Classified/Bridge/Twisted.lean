module

public import Bridge.GraphDegree
public import Bridge.TrialityRows
public import Bridge.TwistedRows

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted Layers
open CFSG.Blueprint
set_option maxHeartbeats 1500000

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ b : N, Commute g (b:G)) → g=1)
    {p f : ℕ}

include hn hc

theorem triality_repetition (h : Actual N .d4Twisted p f) : CosetIndexRepetition G := by
  have ha := (parameters h).1
  have hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^4 ≤ H.index :=
    twisted_index (t:=.D4) frameD4 ha.1 ha.2.1 checkD4
      (show ChevalleyExceptionalModel N .trialityD4 p f from h).2
  by_cases hs : p^f < firstField .d4Twisted
  · exact small_exceptional N hn hc h hs
  by_cases hl : p^f < dTrialCut f
  · have ht := dTriallimits f
    have hf : f < 8 := by
      by_contra! hh
      exact hl.not_ge ((ht.2 hh).trans (Nat.pow_le_pow_left ha.1.two_le f))
    have hp := (Nat.le_self_pow ha.2.1.ne' p).trans_lt (hl.trans ht.1)
    have he := dTrialcover p (List.mem_range.mpr hp) f (List.mem_range.mpr hf)
      ha.1 ha.2.1 (le_of_not_gt hs) hl
    exact from_test N hn hc h (dTrialcovered he) hi
  exact uniform_field N hn hc h (a:=4) (by decide) dTrialCut dTrialcheck
    (le_of_not_gt hs) (le_of_not_gt hl) hi

#print axioms triality_repetition

theorem graph_repetition (h : Actual N .e6Twisted p f) : CosetIndexRepetition G := by
  have ha := (parameters h).1
  have hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^10 ≤ H.index :=
    twisted_index (t:=.E6) frameE6 ha.1 ha.2.1 checkE6
      (show ChevalleyExceptionalModel N .twistedE6 p f from h).2
  by_cases hs : p^f < firstField .e6Twisted
  · exact small_exceptional N hn hc h hs
  by_cases hl : p^f < eGraphCut f
  · have ht := eGraphlimits f
    have hf : f < 8 := by
      by_contra! hh
      exact hl.not_ge ((ht.2 hh).trans (Nat.pow_le_pow_left ha.1.two_le f))
    have hp := (Nat.le_self_pow ha.2.1.ne' p).trans_lt (hl.trans ht.1)
    have he := eGraphcover p (List.mem_range.mpr hp) f (List.mem_range.mpr hf)
      ha.1 ha.2.1 (le_of_not_gt hs) hl
    exact from_test N hn hc h (eGraphcovered he) hi
  exact uniform_field N hn hc h (a:=10) (by decide) eGraphCut eGraphcheck
    (le_of_not_gt hs) (le_of_not_gt hl) hi

#print axioms graph_repetition

end HS.Classified
