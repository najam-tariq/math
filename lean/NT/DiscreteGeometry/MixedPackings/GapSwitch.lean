import NT.DiscreteGeometry.MixedPackings.SliceSensitivity

open Finset Real

namespace TSStack
noncomputable section
namespace Stacking

def increaseGap (S : Stacking) (k : ℤ) : Stacking where
  mark := Function.update S.mark k Gap.tetra
  horizontalOrigin := S.horizontalOrigin
  verticalOrigin := S.verticalOrigin

def gapIncrease : ℝ := maxHeight-1

theorem gapIncrease_pos : 0 < gapIncrease := by
  have h : 2 < sqrt 5 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold gapIncrease maxHeight
  linarith only [h]

/-- An actual O-to-T change shifts precisely the subsequent heights.
Index zero, and the horizontal origin used to define the stacking,
are common to the two realizations. -/
theorem vertical_increaseGap (S : Stacking) {k : ℤ} (hk : 0≤k)
    (hO : S.mark k=Gap.ortho) (j : ℤ) :
    (S.increaseGap k).vertical j = S.vertical j + if k < j then gapIncrease else 0 := by
  let f (i : ℤ) := S.vertical i + if k < i then gapIncrease else 0
  have hf (i : ℤ) : f (i+1) = f i+((S.increaseGap k).mark i).height := by
    change S.vertical (i+1)+(if k < i+1 then gapIncrease else 0) =
      S.vertical i+(if k < i then gapIncrease else 0)+((S.increaseGap k).mark i).height
    rw [S.vertical_succ]
    rcases lt_trichotomy i k with hl|he|hr
    · have h1 : ¬ k < i+1 := by omega
      have h0 : ¬ k < i := by omega
      rw [if_neg h1,if_neg h0]
      simp [increaseGap,Function.update_of_ne hl.ne]
    · subst i
      rw [if_pos (by omega : k < k+1),if_neg (by omega : ¬k < k),hO]
      simp [increaseGap,Gap.height,gapIncrease,maxHeight]
    · have h1 : k < i+1 := by omega
      rw [if_pos h1,if_pos hr]
      simp only [increaseGap,Function.update_of_ne hr.ne']
      ring
  change (S.increaseGap k).vertical j=f j
  induction j using Int.induction_on with
  | zero =>
    change (S.increaseGap k).vertical 0 = S.vertical 0 + (if k < 0 then gapIncrease else 0)
    simp [vertical,increaseGap,twoSidedSum_zero,not_lt_of_ge hk]
  | succ j ih =>
    rw [(S.increaseGap k).vertical_succ,hf,ih]
  | pred j ih =>
    have h := (S.increaseGap k).vertical_succ (-(j:ℤ)-1)
    have h' := hf (-(j:ℤ)-1)
    rw [sub_add_cancel,ih] at h
    rw [sub_add_cancel] at h'
    linarith only [h,h']

theorem actual_gap_switch_slice_response (S : Stacking) {R : ℝ} (hR : 16*maxHeight≤R)
    {k : ℤ} (hk : 0≤k) (hO : S.mark k=Gap.ortho)
    (h₀ : 0≤S.vertical k) (h₁ : S.vertical k≤R/4) :
    ∃ J : Finset ℤ, ∀ F : Finset ℤ, J⊆F →
      gapIncrease*R^3/(64*maxHeight) ≤
        (∑ j ∈ F, slice R (S.vertical j))-
          (∑ j ∈ F, slice R ((S.increaseGap k).vertical j)) := by
  have hH : 0 < maxHeight := maxHeight_pos
  have hδ : gapIncrease≤R/4 := by
    unfold gapIncrease
    linarith only [hR,hH]
  exact S.one_gap_slice_mass_response hR gapIncrease_pos.le hδ h₀ h₁
    (S.increaseGap k).vertical (S.vertical_increaseGap hk hO)

end Stacking

#print axioms Stacking.actual_gap_switch_slice_response

end
end TSStack
