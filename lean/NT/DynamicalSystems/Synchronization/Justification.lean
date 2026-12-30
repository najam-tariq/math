import NT.DynamicalSystems.Synchronization.Statement

namespace Mirollo

open Finset Set Filter MeasureTheory
noncomputable section

/-- A 14-vertex cascade cannot still be recruiting after 14 rounds.
Each strict round adds a new vertex and a nonchanging round is permanent. -/
theorem fires_stabilized (t : Voltages) (q : ℝ) : grow t q (fires t q)=fires t q := by
  change grow t q (rounds t q 14)=rounds t q 14
  by_contra hn
  have hstrict (k : ℕ) (hk : k≤14) : rounds t q k ≠ rounds t q (k+1) := by
    intro h
    have hfixed : grow t q (rounds t q k)=rounds t q k := by
      rw [←rounds_succ,←h]
    have hstay (j : ℕ) : rounds t q (k+j)=rounds t q k := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.add_succ,rounds_succ,ih,hfixed]
    have hs : rounds t q 14=rounds t q k := by
      simpa only [Nat.add_sub_of_le hk] using hstay (14-k)
    exact hn (by rw [hs,hfixed])
  have hcard (k : ℕ) (hk : k≤15) : k≤(rounds t q k).card := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hk' : k≤14 := by omega
      have ht : rounds t q k ⊂ rounds t q (k+1) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨rounds_monotone t q (Nat.le_succ k),hstrict k hk'⟩
      have hlt := Finset.card_lt_card ht
      have hle := ih (by omega)
      omega
  have hl := hcard 15 (by norm_num)
  have hr := Finset.card_le_card (subset_univ (rounds t q 15))
  norm_num at hr
  omega

theorem fires_least_closed (t : Voltages) {q : ℝ} (hq : 0≤q) (S : Finset V)
    (hs : grow t q S⊆S) : fires t q⊆S := by
  have h (n : ℕ) : rounds t q n⊆S := by
    induction n with
    | zero => simp [rounds]
    | succ n ih =>
      rw [rounds_succ]
      exact (grow_mono t hq ih).trans hs
  exact h 14

/-- Phases at reset are admitted in the source's phase convention. -/
def sourceCube : Set Voltages := {φ | ∀ i : V, 0≤φ i ∧ φ i<1}

theorem sourceCube_measurable : MeasurableSet sourceCube := by
  have he : sourceCube=⋂ i : V,{φ : Voltages | 0≤φ i ∧ φ i<1} := by
    ext φ
    simp [sourceCube]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply i) measurable_const)

/-- In particular the source's almost-all prediction also fails on the
half-open unit phase cube, not just on the strictly interior phases. -/
theorem not_ae_on_source_cube :
    ¬ (∀ᵐ φ ∂volume.restrict sourceCube, EventualUnison 1 (phaseTimers φ)) := by
  intro h
  rw [ae_restrict_iff' sourceCube_measurable] at h
  have hz : ∀ᵐ φ ∂(volume : Measure Voltages), φ∉basin := h.mono fun φ hf hb => by
    have hc : φ∈sourceCube := fun i => ⟨(hb.1 i).1.le,(hb.1 i).2⟩
    exact box_never_unison hb.2 (hf hc)
  rw [ae_iff] at hz
  have hzero : volume basin=0 := by simpa using hz
  exact (ne_of_gt basin_positive) hzero

#print axioms fires_stabilized
#print axioms not_ae_on_source_cube

end
end Mirollo
