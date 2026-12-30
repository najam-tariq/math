import NT.DynamicalSystems.SpatialUniversality.HarmonicParameter

namespace FeigenbaumSpatial.Parameter

open Set Function Filter
open scoped Topology

/-- Once the pinned accumulation parameter has the infinite word, it
is the limit selected by exact periods exactly when no earlier
parameter has that same infinite word. -/
theorem least_harmonic_matches_pin_iff
    {f : ℝ → ℝ} {c seed A b : ℝ} {infinite : KneadingCode}
    (hA : IsLeast {p | seed≤p ∧ orbitCode f c p=infinite} A)
    (hb : seed≤b) (hcode : orbitCode f c b=infinite) :
    A=b ↔ ∀ p∈Ico seed b, orbitCode f c p≠infinite := by
  constructor
  · rintro rfl p hp hpeq
    exact not_le_of_gt hp.2 (hA.2 ⟨hp.1,hpeq⟩)
  · intro h
    have hAb : A≤b := hA.2 ⟨hb,hcode⟩
    by_contra hne
    exact h A ⟨hA.1.1,lt_of_le_of_ne hAb hne⟩ hA.1.2

/-- The archived pinned limit is the limit of the first exact-period
parameters if and only if the earlier harmonic parameter exclusion is
proved for this same family. -/
theorem first_sequence_tendsto_pinned_iff
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c b : ℝ} (hc : deriv f c=0)
    {pins : ℕ → ℝ} (hpins : StrictMono pins) (hb : ∀ n, pins n≤b)
    (hper : ∀ n, leastPeriodAt f c (pins n)=2^n) {infinite : KneadingCode}
    (hK : KneadingInputs f c pins infinite) (hcode : orbitCode f c b=infinite) :
    Tendsto (firstSequence f c (pins 0)) atTop (𝓝 b) ↔
      ∀ p∈Ico (pins 0) b, orbitCode f c p≠infinite := by
  obtain ⟨A,_,hA,hmin⟩ := first_exact_period_limit_is_least_harmonic hf hc hpins hb hper hK
  rw [← least_harmonic_matches_pin_iff hmin (hb 0) hcode]
  exact ⟨fun h => tendsto_nhds_unique hA h,fun h => h ▸ hA⟩

def rawAfter (f : ℝ → ℝ) (c : ℝ) (n : ℕ) (p : ℝ) : Set ℝ :=
  {u | p<u ∧ IsPeriodicPt (family f u) n c}

/-- The first exact-period parameter is also the first raw return zero
above the old parameter exactly when no earlier parameter in the
bracket has a return whose positive period is a proper divisor. -/
theorem first_raw_iff_no_shorter_recrossing
    {f : ℝ → ℝ} {c p u : ℝ} {n : ℕ} (hn : 0<n)
    (hu : IsLeast (after f c n p) u) :
    IsLeast (rawAfter f c n p) u ↔
      ∀ v∈Ioo p u, ¬∃ d : ℕ, 0<d ∧ d<n ∧ d∣n ∧ IsPeriodicPt (family f v) d c := by
  constructor
  · intro hraw v hv hsmall
    obtain ⟨d,hd,hdl,hdiv,hper⟩ := hsmall
    exact (not_le_of_gt hv.2) (hraw.2 ⟨hv.1,hper.trans_dvd hdiv⟩)
  · intro h
    have he : leastPeriodAt f c u=n := hu.1.2
    refine ⟨⟨hu.1.1,he ▸ isPeriodicPt_minimalPeriod (family f u) c⟩,?_⟩
    intro v hv
    by_contra! hvu
    have hper : IsPeriodicPt (family f v) n c := hv.2
    let d := leastPeriodAt f c v
    have hd : 0<d := hper.minimalPeriod_pos hn
    have hle : d≤n := hper.minimalPeriod_le hn
    by_cases hd' : d=n
    · exact (not_le_of_gt hvu) (hu.2 ⟨hv.1,hd'⟩)
    · exact h v ⟨hv.1,hvu⟩ ⟨d,hd,lt_of_le_of_ne hle hd',hper.minimalPeriod_dvd,
        isPeriodicPt_minimalPeriod _ _⟩

#print axioms first_sequence_tendsto_pinned_iff
#print axioms first_raw_iff_no_shorter_recrossing

end FeigenbaumSpatial.Parameter
