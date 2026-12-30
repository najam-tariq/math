import Witness.LanfordNegativeTrialProfile
import Witness.LanfordFirstNewAtSeam
import Witness.LanfordPhysicalShellEdges
import Witness.LanfordSharedShellPrefix

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid
noncomputable section

/-- The exact negative centers, inherited-edge test, and arbitrary bulk
cover all refer to the same signed family. If the supplied cover fills
the whole open bulk, the chosen centers obey the literal least-new-root rule. -/
theorem LanfordCertifiedNegativeFamily.joined_negative_profile_of_reference {p : WienerCoeffs}
    {g : LanfordCertifiedPhaseGraph p} {G : ℝ→ℝ→ℝ} {c : ℝ}
    (D : LanfordCertifiedNegativeFamily g G c)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) (hc : c<0)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam) (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {I : Set ℝ} (hI : IsCompact I) (hIpos : I⊆Ioc (0:ℝ) lanfordDepth32High)
    (hRef : LanfordShellReference I) :
    let A := g.trialAmplitude c
    let r := (Real.sqrt g.lam)⁻¹
    let T := fun n s => -A s*r^n
    let l := g.previousAmplitude lanfordDepth32High
    l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*r ∧
    ∃ roots : ℕ→ℝ,
      (∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ s∈lanfordTrialBracket,
        |finiteNormalizedTimeReturn G (n+32) (T n s) 1-lanfordRealCoeffMap (g.orbit 32 s) 1|≤ε) ∧
      (∀ᶠ n : ℕ in atTop, ∀ s∈lanfordTrialBracket, ∀ j<n+32,
        finiteNormalizedTimeReturn G j (T n s) 1<0) ∧
      ∀ᶠ n : ℕ in atTop,
        roots n∈lanfordTrialBracket ∧ minimalPeriod (G (T n (roots n))) 0=2^(n+33) ∧
        (∀ s∈lanfordTrialBracket, IsPeriodicPt (G (T n s)) (2^(n+33)) 0 ↔ s=roots n) ∧
        (∀ s∈lanfordPhysicalSharpExclusion l I, ¬IsPeriodicPt (G (T n s)) (2^(n+34)) 0) ∧
        (∀ s∈lanfordExtendedCrossing,
          IsPeriodicPt (G (T n s)) (2^(n+34)) 0 ↔ IsPeriodicPt (G (T n s)) (2^(n+33)) 0) ∧
        (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)⊆I →
          IsLeast {u : ℝ | T n (roots n)<u ∧ ((G u)^[2^(n+34)]) 0=0} (T (n+1) (roots (n+1)))) := by
  intro A r T l
  have hHigh : lanfordDepth32High∈Ioc (0:ℝ) (5/12) := by norm_num [lanfordDepth32High]
  have hY := ((g.extended_seed_preparation hp hN).2 _ (Ioc_subset_Icc_self hHigh)).1
  have hk := g.seedSlope_neg hp hN
  have hL : l∈Ioo (0:ℝ) (89/1000) :=
    ⟨(g.previousAmplitude_bounds hk hY hHigh.1).1,(g.next_bracket_seam hp hN hLo hHi).1⟩
  have hA : A l=A lanfordDepth32High*r := by
    simpa only [one_mul,pow_zero,mul_one,zero_add,pow_one] using g.previousAmplitude_time hk.ne hY c 1 0
  have href := hRef g hp hN
  have hBulk := g.actual_raw_shell_exclusion hp hN hI hIpos hc D.width_pos
    D.match_local D.local_prefix href.1 href.2 (-1) (by norm_num)
  have hInherit := g.actual_inherited_edge hp hN hc D.width_pos
    D.match_local D.local_prefix D.local_tip (d:=-1) (by norm_num)
  have hLower := g.actual_next_bracket_exclusion_sharp hp hN hLo hHi hc D.width_pos
    D.match_local D.local_prefix (d:=-1) (by norm_num)
  have hUpper := g.actual_upper_bulk_strip hp hN hc D.width_pos
    D.match_local D.local_prefix D.local_tip (d:=-1) (by norm_num)
  obtain ⟨roots,hTrial,hU,hPre⟩ := D.trial_profile hp hN hc
  obtain ⟨hAc,hAm,_,_⟩ := g.trialAmplitude_extended hp hN hc
  have hASet : Icc l lanfordDepth32High⊆Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc hL.1.le hHigh.2
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 (by linarith only [hLo]))
  have hTrialNext := (tendsto_add_atTop_nat 1).eventually hTrial
  have hTrialExt : lanfordTrialBracket⊆Icc ((413:ℝ)/1000) lanfordDepth32High :=
    Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  have hInheritedStrip : Icc ((413:ℝ)/1000) lanfordDepth32High⊆lanfordExtendedCrossing :=
    Icc_subset_Icc (by norm_num) hHigh.2
  refine ⟨hL,hA,roots,hU,hPre,?_⟩
  filter_upwards [hTrial,hTrialNext,hBulk,hInherit,hLower,hUpper]
    with n hn hn₁ hbn hin hln hun
  have hExcluded (s : ℝ) (hs : s∈lanfordPhysicalSharpExclusion l I) :
      ¬IsPeriodicPt (G (T n s)) (2^(n+34)) 0 := by
    rcases hs with hs | hs | hs
    · simpa only [l,T,neg_one_mul] using hln s hs
    · simpa only [T,neg_one_mul] using hbn s hs
    · simpa only [T,neg_one_mul] using hun s hs
  have hInherited (s : ℝ) (hs : s∈lanfordExtendedCrossing) :
      IsPeriodicPt (G (T n s)) (2^(n+34)) 0 ↔ IsPeriodicPt (G (T n s)) (2^(n+33)) 0 := by
    simpa only [T,neg_one_mul] using hin s hs
  refine ⟨hn.1,hn.2.1,fun s hs => hn.2.2 s (hTrialExt hs),hExcluded,hInherited,?_⟩
  intro hFull
  have hGap : ∀ s∈Icc l ((413:ℝ)/1000), ¬IsPeriodicPt (G (T n s)) (2^(n+34)) 0 := by
    intro s hs
    apply hExcluded s
    by_cases hu : s≤(8923:ℝ)/100000
    · exact Or.inl ⟨hs.1,hu⟩
    · by_cases hv : s≤(2057:ℝ)/5000
      · exact Or.inr (Or.inl (hFull ⟨(lt_of_not_ge hu).le,hv⟩))
      · exact Or.inr (Or.inr ⟨(lt_of_not_ge hv).le,hs.2⟩)
  have hOld (s : ℝ) (hs : s∈Icc ((413:ℝ)/1000) lanfordDepth32High)
      (hPer : IsPeriodicPt (G (T n s)) (2^(n+34)) 0) : s=roots n :=
    (hn.2.2 s hs).1 ((hInherited s (hInheritedStrip hs)).1 hPer)
  have hNext (s : ℝ) (hs : s∈lanfordTrialBracket)
      (hPer : IsPeriodicPt (G (T (n+1) s)) (2^(n+34)) 0) : s=roots (n+1) :=
    (hn₁.2.2 s (hTrialExt hs)).1 hPer
  have hRoot : IsPeriodicPt (G (T (n+1) (roots (n+1)))) (2^(n+34)) 0 := by
    rw [show n+34=n+1+33 by omega,←hn₁.2.1]
    exact isPeriodicPt_minimalPeriod _ _
  exact first_new_of_negative_scaled_seam (G:=G) (A:=A) (r:=r) (split:=(413:ℝ)/1000)
    hr (hL.2.trans (by norm_num [lanfordDepth32Low])) (hAc.mono hASet) (hAm.mono hASet)
    hn.1 hn₁.1 hA hRoot hOld hGap hNext

theorem LanfordCertifiedNegativeFamily.joined_negative_profile {p : WienerCoeffs}
    {g : LanfordCertifiedPhaseGraph p} {G : ℝ→ℝ→ℝ} {c : ℝ}
    (D : LanfordCertifiedNegativeFamily g G c)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) (hc : c<0)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam) (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {I : Set ℝ} (hI : IsCompact I) (hIpos : I⊆Ioc (0:ℝ) lanfordDepth32High)
    (hCover : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ→ForwardGridTube)
      (vs : ℕ→Row) (e : ℕ→ℝ) (k : ℕ),
      WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)) :
    let A := g.trialAmplitude c
    let r := (Real.sqrt g.lam)⁻¹
    let T := fun n s => -A s*r^n
    let l := g.previousAmplitude lanfordDepth32High
    l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*r ∧
    ∃ roots : ℕ→ℝ,
      (∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ s∈lanfordTrialBracket,
        |finiteNormalizedTimeReturn G (n+32) (T n s) 1-lanfordRealCoeffMap (g.orbit 32 s) 1|≤ε) ∧
      (∀ᶠ n : ℕ in atTop, ∀ s∈lanfordTrialBracket, ∀ j<n+32,
        finiteNormalizedTimeReturn G j (T n s) 1<0) ∧
      ∀ᶠ n : ℕ in atTop,
        roots n∈lanfordTrialBracket ∧ minimalPeriod (G (T n (roots n))) 0=2^(n+33) ∧
        (∀ s∈lanfordTrialBracket, IsPeriodicPt (G (T n s)) (2^(n+33)) 0 ↔ s=roots n) ∧
        (∀ s∈lanfordPhysicalSharpExclusion l I, ¬IsPeriodicPt (G (T n s)) (2^(n+34)) 0) ∧
        (∀ s∈lanfordExtendedCrossing,
          IsPeriodicPt (G (T n s)) (2^(n+34)) 0 ↔ IsPeriodicPt (G (T n s)) (2^(n+33)) 0) ∧
        (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)⊆I →
          IsLeast {u : ℝ | T n (roots n)<u ∧ ((G u)^[2^(n+34)]) 0=0} (T (n+1) (roots (n+1)))) :=
  D.joined_negative_profile_of_reference hp hN hc hLo hHi hI hIpos
    (lanford_shell_reference_of_cover hCover)

#print axioms LanfordCertifiedNegativeFamily.joined_negative_profile_of_reference
#print axioms LanfordCertifiedNegativeFamily.joined_negative_profile

end
end FeigenbaumTangency
