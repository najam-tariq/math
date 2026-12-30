import NT.DynamicalSystems.BasinCrisis.PhysicalBarrierAxisBudgets
import NT.DynamicalSystems.BasinCrisis.ReferenceHeightParameter

namespace BasinCrisis

open Set Function
noncomputable section

/-- Changing either passive reference parameter adds an exact
constant. The lifted angle is never reduced modulo one here. -/
theorem reference_frozen_parameter_sub (k : ℕ) (δ ν ν₀ ε η μ μ₀ : ℝ) :
    referenceRealLift k δ ν ε η μ-referenceRealLift k δ ν₀ ε η μ₀ =
      fun _ : LiftState => (0,ν-ν₀,ε*(μ₀-μ)) := by
  funext p
  change ((4*(k:ℝ)+1)*p.1-(4*(k:ℝ)+1)*p.1,
    referenceCenterLift δ ν ε η μ p-referenceCenterLift δ ν₀ ε η μ₀ p) = _
  apply Prod.ext
  · exact sub_self _
  · apply Prod.ext <;> simp only [referenceCenterLift,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem reference_frozen_parameter_positive_jet_eq (k : ℕ) (δ ν ν₀ ε η μ μ₀ : ℝ)
    (p : LiftState) {j : ℕ} (hj : 1≤j) :
    iteratedFDeriv ℝ j (referenceRealLift k δ ν ε η μ) p =
      iteratedFDeriv ℝ j (referenceRealLift k δ ν₀ ε η μ₀) p := by
  have hC (a b : ℝ) : ContDiff ℝ j (referenceRealLift k δ a ε η b) := by
    rw [←barrierFixedMap_literal_reference k δ ε η (b,a)]
    exact barrierFixedMap_contDiff _ (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η j))
  have h := congrArg (fun g : LiftState→LiftState => iteratedFDeriv ℝ j g p)
    (reference_frozen_parameter_sub k δ ν ν₀ ε η μ μ₀)
  change iteratedFDeriv ℝ j (referenceRealLift k δ ν ε η μ-referenceRealLift k δ ν₀ ε η μ₀) p =
      iteratedFDeriv ℝ j (fun _ : LiftState => (0,ν-ν₀,ε*(μ₀-μ))) p at h
  rw [iteratedFDeriv_sub (hC ν μ) (hC ν₀ μ₀),Pi.sub_apply,
    iteratedFDeriv_const_of_ne (by omega : j≠0),Pi.zero_apply] at h
  exact sub_eq_zero.mp h

/-- The only price of using a single fixed reference across a
parameter window is the explicitly bounded zeroth-order shift. -/
theorem frozen_reference_jet_error_shift
    {L : LiftState→LiftState} {k j : ℕ} {δ ν ν₀ ε η μ μ₀ t : ℝ} {p : LiftState}
    (hL : ContDiffAt ℝ j L p)
    (h : ‖iteratedFDeriv ℝ j (L-referenceRealLift k δ ν ε η μ) p‖≤t) :
    ‖iteratedFDeriv ℝ j (L-referenceRealLift k δ ν₀ ε η μ₀) p‖ ≤
      t+max |ν-ν₀| |ε*(μ₀-μ)| := by
  have hC (a b : ℝ) : ContDiff ℝ j (referenceRealLift k δ a ε η b) := by
    rw [←barrierFixedMap_literal_reference k δ ε η (b,a)]
    exact barrierFixedMap_contDiff _ (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η j))
  by_cases h0 : j=0
  · subst j
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at h ⊢
    have he : L p-referenceRealLift k δ ν₀ ε η μ₀ p =
        (L p-referenceRealLift k δ ν ε η μ p)+(0,ν-ν₀,ε*(μ₀-μ)) := by
      have hh := congrFun (reference_frozen_parameter_sub k δ ν ν₀ ε η μ μ₀) p
      rw [Pi.sub_apply] at hh
      rw [←hh]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    rw [Prod.norm_mk,Prod.norm_mk,norm_zero,max_eq_right (le_max_of_le_left (norm_nonneg _)),Real.norm_eq_abs,
      Real.norm_eq_abs]
  · rw [iteratedFDeriv_sub_apply hL (hC ν μ).contDiffAt] at h
    rw [iteratedFDeriv_sub_apply hL (hC ν₀ μ₀).contDiffAt,
      ←reference_frozen_parameter_positive_jet_eq k δ ν ν₀ ε η μ μ₀ p (show 1≤j by omega)]
    exact h.trans (le_add_of_nonneg_right (le_max_of_le_left (abs_nonneg _)))

#print axioms reference_frozen_parameter_positive_jet_eq
#print axioms frozen_reference_jet_error_shift

end
end BasinCrisis
