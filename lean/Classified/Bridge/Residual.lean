module

public import Bridge.Nonexceptional
public import Bridge.ExceptionalOuter

/-! The remaining work concerns only the explicit simple groups in
`Actual`, above the finite cases with an arithmetic certificate. -/
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    {e : ExceptionalFamily} {p f : ℕ}

include hn hc in
theorem small_exceptional (h : Actual N e p f) (hs : p^f < firstField e) :
    CosetIndexRepetition G := by
  letI := schreier hn
  letI := quotient_solvable_of_outer N hc
  obtain ⟨ha,ho⟩ := parameters h
  exact all_exceptional N e p f ha ho ((quotient_card_dvd_outer N hc).trans (outer_bound h))
    (fun hle => (hs.not_ge hle).elim)

include hn hc in
theorem gap_bound (h : Actual N e p f) {m : ℕ}
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → m ≤ H.index)
    (test : (17 * quotientMassBound (outer e (p^f) f))^24 * (groupOrder (p^f) e:ℚ) < (m:ℚ)^12) :
    CosetIndexRepetition G := by
  letI := schreier hn
  letI := quotient_solvable_of_outer N hc
  have hd := (quotient_card_dvd_outer N hc).trans (outer_bound h)
  have hpos : outer e (p^f) f ≠ 0 := by
    have hf := (parameters h).1.2.1
    unfold outer
    split <;> cases e <;> simp [automorphismFactor] <;> omega
  exact normal_extension_of_solvable_quotient N hpos hd
    (strict_kernel hi (by rw [(parameters h).2]; exact test))

include hn hc in
theorem residual (h : ¬ CosetIndexRepetition G) :
    ∃ e p f, Actual N e p f ∧ firstField e ≤ p^f := by
  obtain ⟨hex,_⟩ := (every_socle N hn hc).resolve_left h
  rcases exceptional_cases hex with ⟨p,f,ht⟩|⟨u,p,f,ha⟩
  · exact (h (tits_repetition N hc ht)).elim
  · exact ⟨u,p,f,ha,le_of_not_gt fun hq => h (small_exceptional N hn hc ha hq)⟩

#print axioms small_exceptional
#print axioms gap_bound
#print axioms residual
end HS.Classified
