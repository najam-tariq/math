import NT.DynamicalSystems.SpatialUniversality.HarmonicParameter

namespace FeigenbaumSpatial.Parameter

open Set

/-- A strict sign disagreement is an open parameter condition. A zero
of an iterate is intentionally not used as an open exclusion test. -/
def strictMismatch (f : ℝ → ℝ) (c : ℝ) (w : KneadingCode) (i : ℕ) : Set ℝ :=
  {p | (returned f (i+1) (p,c)<c ∧ w i≠.left) ∨
       (c<returned f (i+1) (p,c) ∧ w i≠.right)}

theorem strictMismatch_isOpen {f : ℝ → ℝ} (hf : Continuous f)
    (c : ℝ) (w : KneadingCode) (i : ℕ) : IsOpen (strictMismatch f c w i) := by
  have h : Continuous (fun p => returned f (i+1) (p,c)) :=
    (returned_continuous hf _).comp (continuous_id.prodMk continuous_const)
  change IsOpen (({p | returned f (i+1) (p,c)<c} ∩ {p : ℝ | w i≠.left}) ∪
    ({p | c<returned f (i+1) (p,c)} ∩ {p : ℝ | w i≠.right}))
  have hL : IsOpen {p : ℝ | w i≠.left} := isOpen_const
  have hR : IsOpen {p : ℝ | w i≠.right} := isOpen_const
  exact ((isOpen_lt h continuous_const).inter hL).union
    ((isOpen_lt continuous_const h).inter hR)

theorem code_ne_of_strictMismatch {f : ℝ → ℝ} {c p : ℝ} {w : KneadingCode} {i : ℕ}
    (h : p∈strictMismatch f c w i) : orbitCode f c p≠w := by
  intro he
  have he' := congrFun he i
  rcases h with ⟨hR,hw⟩|⟨hR,hw⟩
  · exact hw (by simpa only [orbitCode,sideOf,if_pos hR] using he'.symm)
  · exact hw (by simpa only [orbitCode,sideOf,if_neg (not_lt_of_gt hR),if_pos hR] using he'.symm)

/-- For a compact transition interval, a pointwise exclusion by strict
sign tests implies existence of a finite list of tested iterates.
This reduces the certification format; it does not supply the
pointwise sign exclusions for the archived family. -/
theorem finite_strict_exclusion_on_compact {f : ℝ → ℝ} (hf : Continuous f)
    {c : ℝ} {w : KneadingCode} {J : Set ℝ} (hJ : IsCompact J)
    (hcover : ∀ p∈J, ∃ i, p∈strictMismatch f c w i) :
    ∃ is : Finset ℕ, ∀ p∈J, ∃ i∈is, p∈strictMismatch f c w i := by
  have hU : J⊆⋃ i, strictMismatch f c w i := fun p hp =>
    Set.mem_iUnion.mpr (hcover p hp)
  obtain ⟨I,hI⟩ := hJ.elim_finite_subcover (strictMismatch f c w)
    (strictMismatch_isOpen hf c w) hU
  refine ⟨I,?_⟩
  intro p hp
  obtain ⟨i,hi,hpi⟩ := Set.mem_iUnion₂.mp (hI hp)
  exact ⟨i,hi,hpi⟩

#print axioms finite_strict_exclusion_on_compact

end FeigenbaumSpatial.Parameter
