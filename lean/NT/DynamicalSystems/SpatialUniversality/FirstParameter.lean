import NT.DynamicalSystems.SpatialUniversality.ParameterContraction

namespace FeigenbaumSpatial.Parameter

open Set Filter Function
open scoped Topology

noncomputable def leastPeriodAt (f : ℝ → ℝ) (c p : ℝ) : ℕ := minimalPeriod (family f p) c

def exactParameters (f : ℝ → ℝ) (c : ℝ) (n : ℕ) : Set ℝ :=
  {p | leastPeriodAt f c p=n}

/-- The exact-period condition is closed, not just the raw zero
condition. A limit with smaller period would force all nearby positive
periods to divide a smaller return, contradicting exactness. -/
theorem exactParameters_isClosed {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {c : ℝ} (hc : deriv f c=0) {n : ℕ} (hn : 0<n) :
    IsClosed (exactParameters f c n) := by
  apply closure_subset_iff_isClosed.mp
  intro p hp
  let roots := {p : ℝ | (family f p)^[n] c=c}
  have hR : Continuous (fun p => (family f p)^[n] c) :=
    (returned_continuous hf.continuous n).comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed roots := isClosed_eq hR continuous_const
  have hsub : exactParameters f c n ⊆ roots := by
    intro x hx
    change leastPeriodAt f c x=n at hx
    change IsPeriodicPt (family f x) n c
    rw [← hx]
    exact isPeriodicPt_minimalPeriod _ _
  have hR₀ : IsPeriodicPt (family f p) n c :=
    hclosed.closure_subset (closure_mono hsub hp)
  change leastPeriodAt f c p=n
  let d := leastPeriodAt f c p
  have hdpos : 0<d := hR₀.minimalPeriod_pos hn
  have hdle : d≤n := hR₀.minimalPeriod_le hn
  by_contra hne
  have hdlt : d<n := lt_of_le_of_ne hdle hne
  have hdper : IsPeriodicPt (family f p) d c := isPeriodicPt_minimalPeriod _ _
  have hlocal := nearby_periodic_critical_returns hf hc hdpos hdper
  have he : ∀ᶠ x in 𝓝 p, x∉exactParameters f c n := by
    filter_upwards [hlocal] with x hxlocal hx
    have hp' : IsPeriodicPt (family f x) n c := hsub hx
    have hle : leastPeriodAt f c x≤d := (hxlocal n hn hp').minimalPeriod_le hdpos
    change leastPeriodAt f c x=n at hx
    exact (not_le_of_gt hdlt) (hx ▸ hle)
  exact (mem_closure_iff_frequently.mp hp) he

def after (f : ℝ → ℝ) (c : ℝ) (n : ℕ) (p : ℝ) : Set ℝ :=
  {u | p<u ∧ leastPeriodAt f c u=n}

/-- If a later pin has the next period, the first exact-period root
above the preceding parameter is attained, at or before that pin. -/
theorem exists_first_in_bracket {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c : ℝ} (hc : deriv f c=0)
    {p q : ℝ} (hpq : p<q) {m n : ℕ} (hmn : m<n)
    (hp : leastPeriodAt f c p=m) (hq : leastPeriodAt f c q=n) :
    ∃ u, IsLeast (after f c n p) u ∧ u≤q := by
  let S := Icc p q ∩ exactParameters f c n
  have hn : 0<n := Nat.zero_lt_of_lt hmn
  have hS : IsCompact S := isCompact_Icc.inter_right (exactParameters_isClosed hf hc hn)
  have hqS : q∈S := ⟨⟨hpq.le,le_rfl⟩,hq⟩
  obtain ⟨u,hu,hle⟩ := hS.exists_isLeast ⟨q,hqS⟩
  have hup : p<u := by
    refine lt_of_le_of_ne hu.1.1 ?_
    intro he
    have h'n : leastPeriodAt f c u=n := hu.2
    rw [← he,hp] at h'n
    exact hmn.ne h'n
  refine ⟨u,⟨⟨hup,hu.2⟩,?_⟩,hu.1.2⟩
  intro v hv
  by_cases hvq : v≤q
  · exact hle ⟨⟨hv.1.le,hvq⟩,hv.2⟩
  · exact hu.1.2.trans (le_of_not_ge hvq)

noncomputable def firstSequence (f : ℝ → ℝ) (c seed : ℝ) : ℕ → ℝ
  | 0 => seed
  | n+1 => sInf (after f c (2^(n+1)) (firstSequence f c seed n))

theorem pow_two_strictMono : StrictMono (fun n : ℕ => (2:ℕ)^n) :=
  pow_right_strictMono₀ (by decide)

theorem firstSequence_properties {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {c : ℝ} (hc : deriv f c=0) {pins : ℕ → ℝ} (hpins : StrictMono pins)
    (hper : ∀ n, leastPeriodAt f c (pins n)=2^n) :
    let a := firstSequence f c (pins 0)
    (∀ n, leastPeriodAt f c (a n)=2^n ∧ a n≤pins n) ∧
      ∀ n, IsLeast (after f c (2^(n+1)) (a n)) (a (n+1)) := by
  let a := firstSequence f c (pins 0)
  have step (n : ℕ) (hn : leastPeriodAt f c (a n)=2^n ∧ a n≤pins n) :
      IsLeast (after f c (2^(n+1)) (a n)) (a (n+1)) ∧ a (n+1)≤pins (n+1) := by
    obtain ⟨u,hu,hub⟩ := exists_first_in_bracket hf hc
      (hn.2.trans_lt (hpins (Nat.lt_succ_self n))) (pow_two_strictMono (Nat.lt_succ_self n))
      hn.1 (hper (n+1))
    have he : a (n+1)=u := hu.csInf_eq
    exact ⟨he.symm ▸ hu,he.symm ▸ hub⟩
  have hmain (n : ℕ) : leastPeriodAt f c (a n)=2^n ∧ a n≤pins n := by
    induction n with
    | zero => exact ⟨hper 0,le_rfl⟩
    | succ n ih => exact ⟨(step n ih).1.1.2,(step n ih).2⟩
  exact ⟨hmain,fun n => (step n (hmain n)).1⟩

#print axioms firstSequence_properties

end FeigenbaumSpatial.Parameter
