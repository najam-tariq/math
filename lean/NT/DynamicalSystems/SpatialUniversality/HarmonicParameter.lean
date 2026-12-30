import NT.DynamicalSystems.SpatialUniversality.FirstParameter

namespace FeigenbaumSpatial.Parameter

open Set Filter Function
open scoped Topology

inductive Side
  | left | critical | right
  deriving DecidableEq

abbrev KneadingCode := ℕ → Side

def Side.rank : Side → ℕ
  | .left => 0
  | .critical => 1
  | .right => 2

noncomputable def sideOf (c x : ℝ) : Side :=
  if x<c then .left else if c<x then .right else .critical

def rightCount (code : KneadingCode) (n : ℕ) : ℕ :=
  ((List.range n).filter (fun j => decide (code j=Side.right))).length

/-- Comparison at the first differing symbol, reversed when the common
prefix has an odd number of right-branch visits. A common critical
symbol terminates the comparison. -/
def ParityLess (C D : KneadingCode) : Prop :=
  ∃ n : ℕ, (∀ i<n, C i=D i ∧ C i≠.critical) ∧
    ((Even (rightCount C n) ∧ (C n).rank<(D n).rank) ∨
     (Odd (rightCount C n) ∧ (D n).rank<(C n).rank))

noncomputable def orbitCode (f : ℝ → ℝ) (c p : ℝ) (n : ℕ) : Side :=
  sideOf c (returned f (n+1) (p,c))

lemma sideOf_critical {c x : ℝ} : sideOf c x=.critical ↔ x=c := by
  unfold sideOf
  split
  · rename_i h
    simp [h.ne]
  · rename_i h
    split
    · rename_i h'
      simp [h'.ne']
    · rename_i h'
      simp [le_antisymm (le_of_not_gt h') (le_of_not_gt h)]

lemma orbitCode_critical_iff {f : ℝ → ℝ} {c p : ℝ} {n : ℕ} :
    orbitCode f c p n=.critical ↔ IsPeriodicPt (family f p) (n+1) c :=
  sideOf_critical

theorem period_eq_of_code_eq {f : ℝ → ℝ} {c p q : ℝ}
    (h : orbitCode f c p=orbitCode f c q) :
    leastPeriodAt f c p=leastPeriodAt f c q := by
  have he (n : ℕ) (hn : 0<n) : IsPeriodicPt (family f p) n c ↔
      IsPeriodicPt (family f q) n c := by
    cases n with
    | zero => omega
    | succ n =>
      rw [← orbitCode_critical_iff, ← orbitCode_critical_iff, congrFun h n]
  let a := leastPeriodAt f c p
  let b := leastPeriodAt f c q
  by_cases ha : a=0
  · by_contra hne
    have hb : 0<b := Nat.pos_of_ne_zero (fun hb => hne (ha.trans hb.symm))
    have hap := (he b hb).mpr (isPeriodicPt_minimalPeriod _ _)
    exact (Nat.ne_of_gt (hap.minimalPeriod_pos hb)) ha
  · have hap : 0<a := Nat.pos_of_ne_zero ha
    have hbc := (he a hap).mp (isPeriodicPt_minimalPeriod _ _)
    have hb : 0<b := hbc.minimalPeriod_pos hap
    have hac := (he b hb).mpr (isPeriodicPt_minimalPeriod _ _)
    exact le_antisymm (hac.minimalPeriod_le hb) (hbc.minimalPeriod_le hap)

lemma eventually_orbitCode_eq {f : ℝ → ℝ} (hf : Continuous f) {c p : ℝ} {i : ℕ}
    (h : ¬ IsPeriodicPt (family f p) (i+1) c) :
    ∀ᶠ q in 𝓝 p, orbitCode f c q i=orbitCode f c p i := by
  let R := fun q => returned f (i+1) (q,c)
  have hR : Continuous R :=
    (returned_continuous hf _).comp (continuous_id.prodMk continuous_const)
  have hne : R p≠c := h
  obtain hl|hr := lt_or_gt_of_ne hne
  · filter_upwards [hR.continuousAt.tendsto.eventually (gt_mem_nhds hl)] with q hq
    simp only [orbitCode,sideOf]
    rw [if_pos (show returned f (i+1) (q,c)<c from hq),
      if_pos (show returned f (i+1) (p,c)<c from hl)]
  · filter_upwards [hR.continuousAt.tendsto.eventually (lt_mem_nhds hr)] with q hq
    simp only [orbitCode,sideOf]
    rw [if_neg (not_lt_of_gt (show c<returned f (i+1) (q,c) from hq)),
      if_neg (not_lt_of_gt (show c<returned f (i+1) (p,c) from hr)),if_pos hq,if_pos hr]

/-- The needed classical kneading inputs, isolated from the analytic
local contraction and the parameter selection. The pins are actual
parameters of this family, so their finite words are admissible.
The least-word input is the one obtained using the monotone quadratic
reference family. No monotonicity of this particular family is assumed. -/
structure KneadingInputs (f : ℝ → ℝ) (c : ℝ) (pins : ℕ → ℝ)
    (infinite : KneadingCode) : Prop where
  harmonic_increasing : ∀ n, ParityLess (orbitCode f c (pins n)) (orbitCode f c (pins (n+1)))
  least_finite_word : ∀ n p, leastPeriodAt f c p=2^n →
    orbitCode f c (pins n)=orbitCode f c p ∨ ParityLess (orbitCode f c (pins n)) (orbitCode f c p)
  interpolate : ∀ n p q, p<q →
    ParityLess (orbitCode f c p) (orbitCode f c (pins (n+1))) →
    ParityLess (orbitCode f c (pins (n+1))) (orbitCode f c q) →
    ∃ t∈Ioo p q, orbitCode f c t=orbitCode f c (pins (n+1))
  below_infinite : ∀ n, ParityLess (orbitCode f c (pins n)) infinite
  repeat_prefix : ∀ j, ∀ᶠ n in atTop, orbitCode f c (pins n) j=infinite j

theorem firstSequence_harmonic {f : ℝ → ℝ} {c : ℝ} {pins : ℕ → ℝ} {infinite : KneadingCode}
    (hK : KneadingInputs f c pins infinite)
    (hper : ∀ n, leastPeriodAt f c (pins n)=2^n)
    (a : ℕ → ℝ) (h0 : a 0=pins 0)
    (ha : ∀ n, leastPeriodAt f c (a n)=2^n)
    (hfirst : ∀ n, IsLeast (after f c (2^(n+1)) (a n)) (a (n+1))) :
    ∀ n, orbitCode f c (a n)=orbitCode f c (pins n) := by
  intro n
  induction n with
  | zero => rw [h0]
  | succ n ih =>
    rcases hK.least_finite_word (n+1) (a (n+1)) (ha _) with he | hlt
    · exact he.symm
    · obtain ⟨t,ht,htc⟩ := hK.interpolate n (a n) (a (n+1)) (hfirst n).1.1
        (ih.symm ▸ hK.harmonic_increasing n) hlt
      have htp := (period_eq_of_code_eq htc).trans (hper (n+1))
      exact (not_lt_of_ge ((hfirst n).2 ⟨ht.1,htp⟩) ht.2).elim

theorem unbounded_period_limit_nonperiodic {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {c A : ℝ} (hc : deriv f c=0) {a : ℕ → ℝ}
    (hA : Tendsto a atTop (𝓝 A)) (ha : ∀ n, leastPeriodAt f c (a n)=2^n) :
    ∀ d>0, ¬ IsPeriodicPt (family f A) d c := by
  intro d hd hp
  have hnear := hA.eventually (nearby_periodic_critical_returns hf hc hd hp)
  have hlarge : ∀ᶠ n : ℕ in atTop, d<2^n := by
    filter_upwards [eventually_ge_atTop d] with n hn
    exact hn.trans_lt n.lt_two_pow_self
  have hcontra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hnear,hlarge] with n hn hb
    have hper : IsPeriodicPt (family f (a n)) (2^n) c := by
      rw [← ha n]
      exact isPeriodicPt_minimalPeriod _ _
    have hdper := hn (2^n) (by positivity) hper
    exact (not_le_of_gt hb) (ha n ▸ hdper.minimalPeriod_le hd)
  exact hcontra.exists.elim (fun _ h => h)

/-- The least harmonic parameter criterion for the exact-period reading
of Feigenbaum's selection. Bounded ordered pins guarantee the branch
exists, but do not identify its limit with the pinned accumulation
parameter. -/
theorem first_exact_period_limit_is_least_harmonic
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c b : ℝ} (hc : deriv f c=0)
    {pins : ℕ → ℝ} (hpins : StrictMono pins) (hb : ∀ n, pins n≤b)
    (hper : ∀ n, leastPeriodAt f c (pins n)=2^n) {infinite : KneadingCode}
    (hK : KneadingInputs f c pins infinite) :
    let a := firstSequence f c (pins 0)
    ∃ A≤b, Tendsto a atTop (𝓝 A) ∧
      IsLeast {p | pins 0≤p ∧ orbitCode f c p=infinite} A := by
  let a := firstSequence f c (pins 0)
  obtain ⟨ha,hn⟩ := firstSequence_properties hf hc hpins hper
  have h0 : a 0=pins 0 := rfl
  have hcode := firstSequence_harmonic hK hper a h0 (fun n => (ha n).1) hn
  have hmono : StrictMono a := strictMono_nat_of_lt_succ (fun n => (hn n).1.1)
  have hbd : BddAbove (range a) := ⟨b,forall_mem_range.mpr (fun n => (ha n).2.trans (hb n))⟩
  let A := ⨆ n, a n
  have hA := tendsto_atTop_ciSup hmono.monotone hbd
  have hnc := unbounded_period_limit_nonperiodic hf hc hA (fun n => (ha n).1)
  have hcodeA : orbitCode f c A=infinite := by
    funext i
    have hstable := hA.eventually (eventually_orbitCode_eq hf.continuous (hnc (i+1) (by omega)))
    have he : ∀ᶠ n : ℕ in atTop, orbitCode f c A i=infinite i := by
      filter_upwards [hstable,hK.repeat_prefix i] with n hs hp
      rw [← hs,hcode n,hp]
    exact he.exists.choose_spec
  refine ⟨A,ciSup_le (fun n => (ha n).2.trans (hb n)),hA,
    ⟨⟨by rw [← h0]; exact le_ciSup hbd 0,hcodeA⟩,?_⟩⟩
  intro p hp
  have hpa (n : ℕ) : a n<p := by
    induction n with
    | zero =>
      have hne : a 0≠p := by
        intro he
        have hper' : IsPeriodicPt (family f (a 0)) 1 c := by
          rw [show (1:ℕ)=2^0 by simp,← (ha 0).1]
          exact isPeriodicPt_minimalPeriod _ _
        have hcrit : infinite 0=.critical := by
          rw [← hp.2,← he]
          exact orbitCode_critical_iff.mpr hper'
        have hstable := hK.repeat_prefix 0
        have hevent : ∀ᶠ n : ℕ in atTop, False := by
          filter_upwards [hstable,eventually_ge_atTop 1] with n hn' h1
          have hperiod : IsPeriodicPt (family f (pins n)) 1 c :=
            orbitCode_critical_iff.mp (hn'.trans hcrit)
          have hle := hperiod.minimalPeriod_le (by decide : 0<1)
          change leastPeriodAt f c (pins n)≤1 at hle
          rw [hper] at hle
          exact (not_le_of_gt (pow_two_strictMono (show 0<n by omega))) hle
        exact hevent.exists.elim (fun _ h => h)
      exact lt_of_le_of_ne (h0.symm ▸ hp.1) hne
    | succ n ih =>
      have h1 : ParityLess (orbitCode f c (a n)) (orbitCode f c (pins (n+1))) :=
        (hcode n).symm ▸ hK.harmonic_increasing n
      have h2 : ParityLess (orbitCode f c (pins (n+1))) (orbitCode f c p) :=
        hp.2.symm ▸ hK.below_infinite (n+1)
      obtain ⟨t,ht,htc⟩ := hK.interpolate n _ _ ih h1 h2
      exact ((hn n).2 ⟨ht.1,(period_eq_of_code_eq htc).trans (hper _)⟩).trans_lt ht.2
  exact ciSup_le (fun n => (hpa n).le)

#print axioms first_exact_period_limit_is_least_harmonic

end FeigenbaumSpatial.Parameter
