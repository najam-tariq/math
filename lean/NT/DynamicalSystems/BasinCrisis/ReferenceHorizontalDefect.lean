import NT.DynamicalSystems.BasinCrisis.ReferenceLiftRobustCone

namespace BasinCrisis

open Real Set Function
open scoped Topology

noncomputable section

theorem referenceRealLift_contDiff (k : ℕ) (δ ν ε η μ : ℝ) :
    ContDiff ℝ 2 (referenceRealLift k δ ν ε η μ) := by
  unfold referenceRealLift
  exact (contDiff_const.mul contDiff_fst).prodMk (referenceCenterLift_contDiff δ ν ε η μ)

theorem referenceRealLift_deck (k : ℕ) (δ ν ε η μ : ℝ) (j l : ℤ) (p : LiftState) :
    referenceRealLift k δ ν ε η μ (p+deckTranslation j l)=
      referenceRealLift k δ ν ε η μ p+((4*(k:ℝ)+1)*(j:ℝ),((l:ℝ),0)) := by
  apply Prod.ext
  · simp only [referenceRealLift,deckTranslation,Prod.fst_add,mul_add]
  · exact referenceCenterLift_equivariant δ ν ε η μ j l p

/-- The reference first coordinate is affine, so the entire
first coordinate of its Hessian vanishes. -/
theorem reference_horizontal_hessian_zero (k : ℕ) (δ ν ε η μ : ℝ)
    (p u v : LiftState) :
    (fderiv ℝ (fderiv ℝ (referenceRealLift k δ ν ε η μ)) p u v).1=0 := by
  let R := referenceRealLift k δ ν ε η μ
  let a : ℝ→LiftState := fun t => p+t • u
  have ha : HasDerivAt a u 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p
  have hF : HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) p) (a 0) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ R) := (referenceRealLift_contDiff k δ ν ε η μ).fderiv_right (by norm_num)
    simpa only [a,zero_smul,add_zero] using (hd.differentiable_one p).hasFDerivAt
  have hh := (hF.comp_hasDerivAt 0 ha).clm_apply (hasDerivAt_const 0 v)
  have h' : HasDerivAt (fun t => (fderiv ℝ R (a t) v).1)
      (fderiv ℝ (fderiv ℝ R) p u v).1 0 := by
    simpa only [map_zero,add_zero,zero_add] using
      (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).hasFDerivAt.comp_hasDerivAt 0 hh
  have hConst : (fun t => (fderiv ℝ R (a t) v).1) = fun _ => (4*(k:ℝ)+1)*v.1 := by
    funext t
    unfold R
    rw [referenceRealLift_fderiv]
    rfl
  rw [hConst] at h'
  exact h'.unique (hasDerivAt_const 0 _)

/-- The horizontal coupling and Hessian bounds shrink with the
actual derivative errors, independently of the center block.
In particular both bounds are exactly zero at reference. -/
theorem reference_sharpen_horizontal_defect (k : ℕ) (δ ν ε η μ : ℝ)
    (L : LiftState→LiftState) {K : Set LiftState} {Λ B H ρ : ℝ}
    (D : HorizontalConeJetBounds L K Λ 1 B H)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1)
    (hD₁ : ∀ p∈K, ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤ρ)
    (hD₂ : ∀ p∈K, ‖fderiv ℝ (fderiv ℝ L) p -
        fderiv ℝ (fderiv ℝ (referenceRealLift k δ ν ε η μ)) p‖≤ρ) :
    HorizontalConeJetBounds L K Λ ρ B H ∧
    ∀ p∈K, ∀ v : ℝ×ℝ, ‖v‖≤1 → |(fderiv ℝ (fderiv ℝ L) p (1,v) (1,v)).1|≤ρ := by
  refine ⟨⟨D.expander,hρ,D.centerBlock_nonneg,D.hessian_nonneg,?_,
    D.expansion,D.cone,?_,D.centerBlock,D.hessian⟩,?_⟩
  · linarith only [D.curvature_room,hρ₁]
  · intro p hp v
    let L₁ := fderiv ℝ L p
    let R₁ := fderiv ℝ (referenceRealLift k δ ν ε η μ) p
    have hv : ‖((0:ℝ),v)‖=‖v‖ := by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    have hR : (R₁ (0,v)).1=0 := by unfold R₁; rw [referenceRealLift_fderiv]; simp
    have H := norm_fst_le ((L₁-R₁) (0,v))
    change |(L₁ (0,v)).1-(R₁ (0,v)).1|≤_ at H
    rw [hR,sub_zero] at H
    exact H.trans (((L₁-R₁).le_opNorm _).trans (hv ▸ mul_le_mul_of_nonneg_right (hD₁ p hp) (norm_nonneg _)))
  · intro p hp v hv
    let L₂ := fderiv ℝ (fderiv ℝ L) p
    let R₂ := fderiv ℝ (fderiv ℝ (referenceRealLift k δ ν ε η μ)) p
    let u : LiftState := (1,v)
    have hn : ‖u‖=1 := by rw [show u=((1:ℝ),v) from rfl,Prod.norm_mk,norm_one,max_eq_left hv]
    have hR : (R₂ u u).1=0 := reference_horizontal_hessian_zero k δ ν ε η μ p u u
    have H := norm_fst_le ((L₂-R₂) u u)
    change |(L₂ u u).1-(R₂ u u).1|≤_ at H
    rw [hR,sub_zero] at H
    have H₁ := ((L₂-R₂) u).le_opNorm u
    have H₂ := (L₂-R₂).le_opNorm u
    rw [hn,mul_one] at H₁ H₂
    exact H.trans (H₁.trans (H₂.trans (hD₂ p hp)))

#print axioms reference_horizontal_hessian_zero
#print axioms reference_sharpen_horizontal_defect

end
end BasinCrisis
