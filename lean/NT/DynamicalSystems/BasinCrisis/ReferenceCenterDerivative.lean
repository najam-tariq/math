import NT.DynamicalSystems.BasinCrisis.ReferenceCenterRates

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

/-- At reference the two center axes are invariant under the
literal lift derivative. These are its actual diagonal entries. -/
theorem reference_center_derivative (k : ℕ) (δ ν ε η μ : ℝ) (p : LiftState) (v : ℝ×ℝ) :
    fderiv ℝ (referenceRealLift k δ ν ε η μ) p (0,v)=
      (0,(physicalAngularMultiplier δ (liftProjection p)*v.1,
        referenceHeightMultiplier ε (liftProjection p)*v.2)) := by
  let L := referenceRealLift k δ ν ε η μ
  let V : LiftState := (0,v)
  let a : ℝ→LiftState := fun t => p+t • V
  have ha : HasDerivAt a V 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add p
  have hF : HasFDerivAt L (fderiv ℝ L p) (a 0) := by
    rw [show a 0=p by simp [a]]
    exact ((referenceRealLift_contDiff k δ ν ε η μ).differentiable (by norm_num) p).hasFDerivAt
  have hAt := hF.comp_hasDerivAt 0 ha
  let θ (t : ℝ) := p.2.1+t*v.1
  let h (t : ℝ) := p.2.2+t*v.2
  let Z (s : ℝ) := s-ε*radial s+ε*(η*(1-cos (2*π*p.1))-μ)
  have hθ : HasDerivAt θ v.1 0 := by
    simpa only [θ,id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add p.2.1
  have hh : HasDerivAt h v.2 0 := by
    simpa only [h,id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add p.2.2
  have hΘ : HasDerivAt (referenceAngleLift δ ν p.1) (angularMultiplier δ p.1 p.2.1) (θ 0) := by
    rw [show θ 0=p.2.1 by simp [θ]]
    exact referenceAngleLift_hasDerivAt δ ν p.1 p.2.1
  have hZ : HasDerivAt Z (1-ε*deriv radial p.2.2) (h 0) := by
    rw [show h 0=p.2.2 by simp [h]]
    exact ((hasDerivAt_id p.2.2).sub
      (((radial_contDiff 1).differentiable (by norm_num) p.2.2).hasDerivAt.const_mul ε)).add_const _
  have hLiftEq : L ∘ a=fun t =>
      (((4*(k:ℝ)+1)*p.1),(referenceAngleLift δ ν p.1 (θ t),Z (h t))) := by
    funext t
    simp only [Function.comp_def,L,referenceRealLift,referenceCenterLift,referenceAngleLift,Z,a,V,θ,h,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero]
  have hd : HasDerivAt (L ∘ a)
      ((0:ℝ),(angularMultiplier δ p.1 p.2.1*v.1,(1-ε*deriv radial p.2.2)*v.2)) 0 := by
    rw [hLiftEq]
    exact (hasDerivAt_const 0 _).prodMk ((hΘ.comp 0 hθ).prodMk (hZ.comp 0 hh))
  rw [physicalAngularMultiplier_liftProjection]
  exact hAt.unique hd

/-- The derivative of the actual iterated lift restricted to
the reference center plane is the product of the two diagonal
multipliers along the projected orbit. -/
theorem reference_center_iterated_derivative (k : ℕ) (δ ν ε η μ : ℝ)
    (p : LiftState) (v : ℝ×ℝ) (n : ℕ) :
    let F := reference k δ ν ε η μ
    let x := liftProjection p
    fderiv ℝ ((referenceRealLift k δ ν ε η μ)^[n]) p (0,v)=
      (0,(referenceMultiplierProduct F (physicalAngularMultiplier δ) n x*v.1,
          referenceMultiplierProduct F (referenceHeightMultiplier ε) n x*v.2)) := by
  let L := referenceRealLift k δ ν ε η μ
  let F := reference k δ ν ε η μ
  let x := liftProjection p
  have hL : Differentiable ℝ L := (referenceRealLift_contDiff k δ ν ε η μ).differentiable (by norm_num)
  have hLift : Semiconj liftProjection L F := referenceRealLift_semiconj k δ ν ε η μ
  change fderiv ℝ (L^[n]) p (0,v)=_
  induction n with
  | zero =>
    simp only [iterate_zero,fderiv_id,ContinuousLinearMap.id_apply,referenceMultiplierProduct,Finset.range_zero,
      Finset.prod_empty,one_mul]
  | succ n ih =>
    rw [iterate_succ',fderiv_comp p (hL _) ((hL.iterate n) _),ContinuousLinearMap.comp_apply,ih,
      reference_center_derivative]
    rw [hLift.iterate_right]
    simp only [referenceMultiplierProduct,Finset.prod_range_succ,x,F]
    congr 2 <;> ring

theorem reference_ergodic_negative_center_rates
    {δ ν ε η μ ρ B : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hμ : μ≤0) (hμρ : |μ|≤ρ)
    (hεB : ε*B < 1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ m : ProbabilityMeasure State,
      let F := reference k δ ν ε η μ
      Ergodic F (m : Measure State) ∧
      ∀ᵐ p ∂(m : Measure State), ∃ lθ lz : ℝ,
        lθ≤-δ^2/16 ∧ lz≤-(ε^2*η) ∧
        Tendsto (fun n => log (referenceMultiplierProduct F (physicalAngularMultiplier δ) n p)/(n:ℝ))
          atTop (𝓝 lθ) ∧
        Tendsto (fun n => log (referenceMultiplierProduct F (referenceHeightMultiplier ε) n p)/(n:ℝ))
          atTop (𝓝 lz) := by
  obtain ⟨k₀,h⟩ := reference_ergodic_negative_center_means (ν:=ν) hδ hδ' P hμ hμρ hεB hB
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨m,hE,hUpper,_hHor,hAng,hHei⟩ := h k hk
  exact ⟨m,hE,reference_center_scalar_rates hδ hδ' P.positive_step.le hεB hB m hE hUpper hAng hHei⟩

#print axioms reference_center_derivative
#print axioms reference_center_iterated_derivative
#print axioms reference_ergodic_negative_center_rates

end
end BasinCrisis
