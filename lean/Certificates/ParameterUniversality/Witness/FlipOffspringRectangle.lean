import Witness.FlipSecantFactor
import Mathlib.Analysis.Convex.Deriv

namespace FeigenbaumTangency

open Set Function
noncomputable section

/-- A spatial rectangle on the unstable side of a flip certifies
an attracting offspring. The outer face tests the true factored
second return; convexity certifies the transversality of its zero. -/
theorem attracting_daughter_of_left_rectangle {g : ℝ→ℝ} {a c : ℝ}
    (hac : a<c) (hg : ContDiff ℝ 1 g) (hfix : g c=c)
    (hDec : StrictAntiOn g (Icc a c))
    (hFactor : ContDiffOn ℝ 1 (flipSecantFactor g) (Icc a c))
    (hConv : ConvexOn ℝ (Icc a c) (flipSecantFactor g))
    (hLeft : 0<flipSecantFactor g a)
    (hRight : flipSecantFactor g c<0)
    (hSafe : ∀ x∈Ioo a c, -2 < (g x-x)*deriv (flipSecantFactor g) x) :
    ∃ x∈Ioo a c, minimalPeriod g x=2 ∧ |deriv (g^[2]) x|<1 := by
  let F := flipSecantFactor g
  have ha : a∈Icc a c := left_mem_Icc.mpr hac.le
  have hc : c∈Icc a c := right_mem_Icc.mpr hac.le
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hac.le hFactor.continuousOn
    (show 0∈Icc (F c) (F a) from ⟨hRight.le,hLeft.le⟩)
  have hl : a<x := hx.1.lt_of_ne (fun he => hLeft.ne' (he ▸ hz))
  have hr : x<c := hx.2.lt_of_ne (fun he => hRight.ne (he ▸ hz))
  have hd : DifferentiableAt ℝ F x :=
    ((hFactor x hx).differentiableWithinAt (by decide : (1 : WithTop ℕ∞)≠0)).differentiableAt
      (Icc_mem_nhds hl hr)
  have hLT : deriv F x<0 := by
    apply (hConv.deriv_le_slope hx hc hr hd).trans_lt
    rw [slope_def_field,hz,sub_zero]
    exact div_neg_of_neg_of_pos hRight (sub_pos.mpr hr)
  have hmove : x<g x := hr.trans (hfix ▸ hDec hx hc hr)
  exact ⟨x,⟨hl,hr⟩,flipSecantFactor_attracting_pair hg hmove.ne' hz hd.hasDerivAt
    (hSafe x ⟨hl,hr⟩) (mul_neg_of_pos_of_neg (sub_pos.mpr hmove) hLT)⟩

/-- When the tested map is an actual dyadic return, the detected
offspring has precisely the next physical least period. -/
theorem physical_attracting_daughter_of_left_rectangle {f : ℝ→ℝ} (n : ℕ) {a c : ℝ}
    (hac : a<c)
    (hg : ContDiff ℝ 1 (f^[2^n])) (hfix : (f^[2^n]) c=c)
    (hDec : StrictAntiOn (f^[2^n]) (Icc a c))
    (hFactor : ContDiffOn ℝ 1 (flipSecantFactor (f^[2^n])) (Icc a c))
    (hConv : ConvexOn ℝ (Icc a c) (flipSecantFactor (f^[2^n])))
    (hLeft : 0<flipSecantFactor (f^[2^n]) a)
    (hRight : flipSecantFactor (f^[2^n]) c<0)
    (hSafe : ∀ x∈Ioo a c, -2 < ((f^[2^n]) x-x)*deriv (flipSecantFactor (f^[2^n])) x) :
    ∃ x∈Ioo a c, minimalPeriod f x=2^(n+1) ∧ |deriv (f^[2^(n+1)]) x|<1 := by
  obtain ⟨x,hx,hper,hstable⟩ := attracting_daughter_of_left_rectangle
    hac hg hfix hDec hFactor hConv hLeft hRight hSafe
  obtain ⟨hh,he⟩ := dyadic_pair_lifts_to_actual_period n hper
  exact ⟨x,hx,hh,he.symm ▸ hstable⟩

#print axioms attracting_daughter_of_left_rectangle
#print axioms physical_attracting_daughter_of_left_rectangle
end
end FeigenbaumTangency
