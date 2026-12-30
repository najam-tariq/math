/- Frozen reference for family 051. Keep separate from the candidate import graph. -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Filter Finset
open scoped Topology
namespace FixedFractionBell

/-- The subsequence used in the source has two hubs and 2k bath sites. -/
abbrev SystemSize (k : ℕ) := 2*k+2

/-- The error profile is zero on any smaller cut and one at the largest
strictly sub-half cut. It is monotone under inclusion, so the failure
of the implication persists even with that additional property. -/
def gapProfile (k : ℕ) (S : Finset (Fin (SystemSize k))) : ℝ :=
  if k≤S.card then 1 else 0

theorem gapProfile_mono (k : ℕ) : Monotone (gapProfile k) := by
  intro S T hST
  have h := Finset.card_le_card hST
  unfold gapProfile
  by_cases hs : k≤S.card
  · rw [if_pos hs,if_pos (hs.trans h)]
  · rw [if_neg hs]; split <;> norm_num

/-- For any fixed fraction below one half, the gap profile is exactly
zero, uniformly on the full collection of cuts below that fraction. -/
theorem gapProfile_fixed_fraction {α : ℝ} (hα : α<1/2) :
    ∀ᶠ k : ℕ in atTop,∀ S : Finset (Fin (SystemSize k)),
      (S.card:ℝ)≤α*(SystemSize k:ℝ) → gapProfile k S=0 := by
  have hδ : 0<1-2*α := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2*α/(1-2*α))
  filter_upwards [eventually_ge_atTop K] with k hk S hS
  have hcast : (K:ℝ)≤k := by exact_mod_cast hk
  have h := (div_lt_iff₀ hδ).mp (hK.trans_le hcast)
  push_cast [SystemSize] at hS
  have hsk : (S.card:ℝ)<k := by linarith only [h,hS]
  exact if_neg (by exact_mod_cast (not_le.mpr hsk))

theorem gapProfile_largest_cut (k : ℕ) :
    ∃ S : Finset (Fin (SystemSize k)),S.card=k ∧ 2*S.card<SystemSize k ∧
      (∀ T : Finset (Fin (SystemSize k)),2*T.card<SystemSize k → T.card≤S.card) ∧
      gapProfile k S=1 := by
  let e : Fin k ↪ Fin (SystemSize k) := Fin.castLEEmb (by unfold SystemSize; omega)
  let S := Finset.univ.map e
  have hS : S.card=k := by simp [S]
  refine ⟨S,hS,by unfold SystemSize; omega,fun T hT => ?_,?_⟩
  · unfold SystemSize at hT
    omega
  · simp [gapProfile,hS]

/-- This negates precisely the implication from fixed-fraction
convergence to uniformly small error on *all* strictly sub-half cuts.
It is a cut-profile countermodel to the inference, not a quantum state
or a counterexample to Eq. (2.4). -/
theorem fixed_fraction_does_not_control_subhalf :
    ∃ err : ∀ k : ℕ, Finset (Fin (SystemSize k))→ℝ,
      (∀ k,Monotone (err k)) ∧
      (∀ α<1/2,∀ᶠ k : ℕ in atTop,∀ S, (S.card:ℝ)≤α*(SystemSize k:ℝ) → err k S=0) ∧
      (∀ k,∃ S,2*S.card<SystemSize k ∧ err k S=1) := by
  refine ⟨gapProfile,gapProfile_mono,fun _ h => gapProfile_fixed_fraction h,fun k => ?_⟩
  obtain ⟨S,_,hS,_,h⟩ := gapProfile_largest_cut k
  exact ⟨S,hS,h⟩

#print axioms fixed_fraction_does_not_control_subhalf
end FixedFractionBell
