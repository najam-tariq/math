import Witness.LanfordFiniteDepthMonotonicity
import Witness.LanfordBracketedGap

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- At a time with a nonzero preceding prefix, zero of the return
endpoint is the raw doubled-return equation itself. -/
theorem periodic_iff_negative_trial_endpoint {G : ℝ→ℝ→ℝ} {t : ℝ} {n : ℕ}
    (hn : 0< n) (hPre : ∀ j< n, finiteNormalizedTimeReturn G j t 1≠0) :
    IsPeriodicPt (G t) (2^(n+1)) (0:ℝ) ↔ finiteNormalizedTimeReturn G n t 1=0 := by
  have hh := raw_scale_ne_zero_of_finite_prefix (G:=G) (t:=t) hn hPre
  change realReturnScale (G t) (n+1)=0 ↔ _
  rw [finite_return_endpoint_raw_ratio hh.1 hh.2,div_eq_zero_iff,or_iff_left hh.2]

private theorem oldParamMovingLimit_restrict {J I : Set ℝ}
    {Fs : ℕ→ℝ→ℝ→ℝ} {G : ℝ→ℝ→ℝ} (h : OldParamMovingLimit I Fs G) (hJI : J⊆I) :
    OldParamMovingLimit J Fs G := by
  intro s hs x hx hx0 ns ss xs hn hss hxs
  exact h s (hJI hs) x hx hx0 ns ss xs hn (hss.mono_right (nhdsWithin_mono _ hJI)) hxs

/-- The negative center is the only raw root throughout the inherited
band from 0.413 to the upper bracket edge. The short extension below
the bracket has a uniformly negative endpoint. The same data supply
the actual prefix and limiting endpoint used by the gap law. -/
theorem LanfordCertifiedNegativeFamily.trial_profile {p : WienerCoeffs}
    {g : LanfordCertifiedPhaseGraph p} {G : ℝ→ℝ→ℝ} {c : ℝ}
    (D : LanfordCertifiedNegativeFamily g G c)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) (hc : c<0) :
    let T := fun n s => -g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n
    ∃ roots : ℕ→ℝ,
      (∀ᶠ n : ℕ in atTop, roots n∈lanfordTrialBracket ∧
        minimalPeriod (G (T n (roots n))) (0:ℝ)=2^(n+33) ∧
        ∀ s∈Icc ((413:ℝ)/1000) lanfordDepth32High,
          IsPeriodicPt (G (T n s)) (2^(n+33)) (0:ℝ) ↔ s=roots n) ∧
      (∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x∈lanfordTrialBracket,
        |finiteNormalizedTimeReturn G (n+32) (T n x) 1-lanfordRealCoeffMap (g.orbit 32 x) 1|≤ε) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x∈lanfordTrialBracket, ∀ j< n+32,
        finiteNormalizedTimeReturn G j (T n x) 1<0 := by
  classical
  intro T
  let l := (413:ℝ)/1000
  let lo := lanfordDepth32Low
  let hi := lanfordDepth32High
  let J := Icc l (5/12)
  have hJ : IsCompact J := isCompact_Icc
  have hSub : J⊆Ioc (0:ℝ) (5/12) := fun _ hs => ⟨(by norm_num : (0:ℝ)< l).trans_le hs.1,hs.2⟩
  have hEx : J⊆lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [l,lanfordExtendedCrossing])
  have hMove := g.actual_moving_itinerary (N:=32) hp hN hJ hSub hc D.width_pos
    D.match_local D.local_prefix
    (fun j hj s hs => g.extended_reference_windows hp hN j hj s (hEx hs)) (-1) (by norm_num)
  let Y := fun n s => finiteNormalizedTimeReturn G (n+32) (T n s)
  let Z := fun s => lanfordRealCoeffMap (g.orbit 32 s)
  have hY : OldParamMovingLimit J Y Z := by
    simpa only [Y,T,neg_one_mul] using hMove.1 32 le_rfl
  have hPre : ∀ᶠ n : ℕ in atTop, ∀ s∈J, ∀ j< n+32, finiteNormalizedTimeReturn G j (T n s) 1<0 := by
    simpa only [T,neg_one_mul] using hMove.2
  have hLo : l≤ lo := by norm_num [l,lo,lanfordDepth32Low]
  have hHi : hi≤(5:ℝ)/12 := by norm_num [hi,lanfordDepth32High]
  have hOrd : lo≤ hi := by norm_num [lo,hi,lanfordDepth32Low,lanfordDepth32High]
  have hTrial : lanfordTrialBracket⊆J := Icc_subset_Icc hLo hHi
  have hLeft : Icc l lo⊆J := Icc_subset_Icc_right (hOrd.trans hHi)
  have hWide : Icc l hi⊆J := Icc_subset_Icc_right hHi
  obtain ⟨_,hCont,_,hLoSign,_,_,_⟩ := lanford_phase_certified_depth32_bracket hp hN g
  have hLocalNeg (s : ℝ) (hs : s∈Icc l lo) : Z s 1<0 := by
    have he := g.extended_endpoint_slope hp hN s (hEx (hLeft hs))
      lo (hEx (hLeft ⟨hLo,le_rfl⟩)) hs.2
    change (lo-s)/2≤ Z lo 1-Z s 1 at he
    have hSign : Z lo 1≤ -(1:ℝ)/10^8 := hLoSign
    linarith only [he,hs.2,hSign]
  have hLeftNeg := (oldParamMovingLimit_restrict hY hLeft).eventually_neg_endpoint isCompact_Icc hLocalNeg
  have hUniform := (oldParamMovingLimit_restrict hY hTrial).uniform_endpoint isCompact_Icc hCont
  obtain ⟨N,hN₀⟩ := eventually_atTop.mp D.centers
  let roots := fun n : ℕ => if hn : N≤ n then (hN₀ n hn).2.exists.choose else lo
  refine ⟨roots,?_,hUniform,?_⟩
  · filter_upwards [eventually_ge_atTop N,hPre,hLeftNeg] with n hn hPN hLN
    have hCenter : roots n∈lanfordTrialBracket ∧ minimalPeriod (G (T n (roots n))) 0=2^(n+33) := by
      simpa only [roots,dif_pos hn,T] using (hN₀ n hn).2.exists.choose_spec
    have hRaw (s : ℝ) (hs : s∈J) :
        IsPeriodicPt (G (T n s)) (2^(n+33)) 0 ↔ Y n s 1=0 := by
      change IsPeriodicPt (G (T n s)) (2^((n+32)+1)) 0 ↔ _
      exact periodic_iff_negative_trial_endpoint (G:=G) (t:=T n s) (n:=n+32)
        (by omega) (fun j hj => (hPN s hs j hj).ne)
    have hAt : IsPeriodicPt (G (T n (roots n))) (2^(n+33)) 0 := by
      rw [←hCenter.2]
      exact isPeriodicPt_minimalPeriod _ _
    refine ⟨hCenter.1,hCenter.2,?_⟩
    intro s hs
    constructor
    · intro hsRoot
      have hsZero := (hRaw s (hWide hs)).1 hsRoot
      have hRight : lo≤ s := by
        by_contra! hh
        exact (hLN s ⟨hs.1,hh.le⟩).ne hsZero
      have hsTrial : s∈lanfordTrialBracket := ⟨hRight,hs.2⟩
      have hz := (hRaw (roots n) (hTrial hCenter.1)).1 hAt
      have hM := (hN₀ n hn).1.injOn
      exact hM hsTrial hCenter.1 (hsZero.trans hz.symm)
    · intro h
      simpa only [h] using hAt
  · exact hPre.mono (fun n hn s hs => hn s (hTrial hs))

#print axioms periodic_iff_negative_trial_endpoint
#print axioms LanfordCertifiedNegativeFamily.trial_profile

end
end FeigenbaumTangency
