import NT.DynamicalSystems.BasinCrisis.UniformCoupledBlocks

namespace BasinCrisis

open Set Real
open scoped Topology

noncomputable section

/-- Varying the reference threshold adds a constant to the
height output. The first and second derivative fields are
therefore exactly independent of this parameter. -/
theorem reference_lift_height_shift (k : ℕ) (δ ν ε η μ μ' : ℝ) (p : LiftState) :
    referenceRealLift k δ ν ε η μ p =
      referenceRealLift k δ ν ε η μ' p+(0,(0,ε*(μ'-μ))) := by
  apply Prod.ext
  · change (4*(k:ℝ)+1)*p.1=(4*(k:ℝ)+1)*p.1+0
    rw [add_zero]
  · apply Prod.ext
    · simp only [referenceRealLift,referenceCenterLift,Prod.snd_add,Prod.fst_add,add_zero]
    · simp only [referenceRealLift,referenceCenterLift,Prod.snd_add]
      ring

theorem reference_lift_height_first_eq (k : ℕ) (δ ν ε η μ μ' : ℝ) (p : LiftState) :
    fderiv ℝ (referenceRealLift k δ ν ε η μ) p=fderiv ℝ (referenceRealLift k δ ν ε η μ') p := by
  rw [show referenceRealLift k δ ν ε η μ = fun p =>
      referenceRealLift k δ ν ε η μ' p+(0,(0,ε*(μ'-μ))) from
    funext (reference_lift_height_shift k δ ν ε η μ μ')]
  exact (((referenceRealLift_contDiff k δ ν ε η μ').differentiable (by norm_num) p).hasFDerivAt.add_const _).fderiv

theorem reference_lift_height_second_eq (k : ℕ) (δ ν ε η μ μ' : ℝ) (p : LiftState) :
    fderiv ℝ (fderiv ℝ (referenceRealLift k δ ν ε η μ)) p=
      fderiv ℝ (fderiv ℝ (referenceRealLift k δ ν ε η μ')) p :=
  congrArg (fun g : LiftState→LiftOperator => fderiv ℝ g p)
    (funext (reference_lift_height_first_eq k δ ν ε η μ μ'))

theorem UniformLiftJetNear.shift_reference_height {L : LiftState→LiftState}
    {k : ℕ} {δ ν ε η μ μ' lo hi ρ : ℝ}
    (h : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) lo hi ρ) :
    UniformLiftJetNear L (referenceRealLift k δ ν ε η μ') lo hi
      (ρ+|ε*(μ'-μ)|) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have he : L p-referenceRealLift k δ ν ε η μ' p =
        (L p-referenceRealLift k δ ν ε η μ p)+(0,(0,ε*(μ'-μ))) := by
      rw [reference_lift_height_shift k δ ν ε η μ μ' p]
      abel
    have hnorm : ‖((0:ℝ),((0:ℝ),ε*(μ'-μ)))‖=|ε*(μ'-μ)| := by
      simp [Prod.norm_mk,Real.norm_eq_abs, mul_nonneg (abs_nonneg ε) (abs_nonneg (μ'-μ))]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (h.map_error p hp) hnorm.le)
  · intro p hp
    rw [←reference_lift_height_first_eq k δ ν ε η μ μ']
    exact (h.first_error p hp).trans (le_add_of_nonneg_right (abs_nonneg _))
  · intro p hp
    rw [←reference_lift_height_second_eq k δ ν ε η μ μ']
    exact (h.second_error p hp).trans (le_add_of_nonneg_right (abs_nonneg _))

#print axioms reference_lift_height_first_eq
#print axioms reference_lift_height_second_eq
#print axioms UniformLiftJetNear.shift_reference_height

end
end BasinCrisis
