import NT.DiscreteGeometry.MixedPackings.DecayingVelocity

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace TSStack
noncomputable section

/-- The first-order contact inequalities for the velocity
p ↦ A x(p) + u(p), with arbitrary decaying internal term u. -/
def Stacking.affineContactVelocityFeasible (S : Stacking) (A : Mat4)
    (u : LayerIndex → Point) : Prop :=
  ∀ p q : LayerIndex, distSq 0 (S.basisCenter q-S.basisCenter p)=2 →
    let Δ := S.basisCenter q-S.basisCenter p
    0 ≤ dot4 Δ (linear4 A Δ+(u q-u p))

private theorem Stacking.nominalVelocity_of_vanishing (S : Stacking) (A : Mat4)
    (u : LayerIndex → Point) (hu : Tendsto u cofinite (𝓝 0))
    (hf : S.affineContactVelocityFeasible A u) (p q : LayerIndex)
    (hΔ : distSq 0 (S.basisCenter q-S.basisCenter p)=2) :
    0 ≤ dot4 (S.basisCenter q-S.basisCenter p) (linear4 A (S.basisCenter q-S.basisCenter p)) := by
  let Δ := S.basisCenter q-S.basisCenter p
  let v := linear4 A Δ
  have htq := hu.comp (horizontalTranslateIndex_tendsto q)
  have htp := hu.comp (horizontalTranslateIndex_tendsto p)
  have ht := tendsto_const_nhds (x:=v) |>.add (htq.sub htp)
  rw [sub_self,add_zero] at ht
  apply ge_of_tendsto' ((dot4_continuous Δ).continuousAt.tendsto.comp ht)
  intro n
  have h' : distSq 0 (S.basisCenter (horizontalTranslateIndex q n) -
      S.basisCenter (horizontalTranslateIndex p n))=2 := by
    rwa [S.translated_delta]
  have hh := hf (horizontalTranslateIndex p n) (horizontalTranslateIndex q n) h'
  dsimp only at hh
  simpa only [S.translated_delta] using hh

private theorem quadratic4_transpose (A : Mat4) (v : Fin 4 → ℝ) :
    quadratic4 Aᵀ v = quadratic4 A v := by
  unfold quadratic4
  rw [mulVec_transpose,dotProduct_comm v (v ᵥ* A),← dotProduct_mulVec]

private theorem quadratic4_add_transpose (A : Mat4) (v : Fin 4 → ℝ) :
    quadratic4 (A+Aᵀ) v = 2*quadratic4 A v := by
  rw [quadratic4,add_mulVec,dotProduct_add,← quadratic4,← quadratic4,quadratic4_transpose]
  ring

/-- The full affine infinitesimal boundary assertion: if the internal
velocity decays spatially, a feasible affine rate of nonpositive trace
is skew, and the internal velocity vanishes. -/
theorem Stacking.affine_velocity_rigid_of_vanishing (S : Stacking) {k : ℤ}
    (hk : S.mark k=Gap.ortho) (A : Mat4) (u : LayerIndex → Point)
    (htr : trace4 A ≤ 0) (hu : Tendsto u cofinite (𝓝 0))
    (hf : S.affineContactVelocityFeasible A u) : Aᵀ = -A ∧ u=0 := by
  let C := A+Aᵀ
  have hsym : Cᵀ = C := by simp [C,transpose_add,add_comm]
  have hCone : RootCone C := by
    apply S.rootCone_of_tangent_contact_tests hsym hk
    intro p q v he ht
    have hv := S.nominalVelocity_of_vanishing A u hu hf p q (by rwa [he])
    rw [he,dot_linear4_eq_quadratic4] at hv
    change 0 ≤ quadratic4 (A+Aᵀ) (pointVector v)
    rw [quadratic4_add_transpose]
    linarith only [hv]
  have htrC : trace4 C ≤ 0 := by
    simp only [C,trace4,Matrix.add_apply,Matrix.transpose_apply] at *
    linarith only [htr]
  have hZero : C=0 := (rootCone_trace_eq_zero hCone).mp
    (le_antisymm htrC (rootCone_trace_bounds hCone).1)
  have hSkew : Aᵀ=-A := by
    apply eq_neg_of_add_eq_zero_left
    simpa [C,add_comm] using hZero
  have hPure (p q : LayerIndex) (h : distSq 0 (S.basisCenter q-S.basisCenter p)=2) :
      0 ≤ dot4 (S.basisCenter q-S.basisCenter p) (u q-u p) := by
    let Δ := S.basisCenter q-S.basisCenter p
    have hd := quadratic4_add_transpose A (pointVector Δ)
    change quadratic4 C (pointVector Δ) = _ at hd
    rw [hZero,quadratic4,zero_mulVec,dotProduct_zero] at hd
    have hAff0 : dot4 Δ (linear4 A Δ)=0 := by
      rw [dot_linear4_eq_quadratic4]
      linarith only [hd]
    have he := hf p q h
    change 0 ≤ dot4 Δ (linear4 A Δ+(u q-u p)) at he
    rwa [dot4_add_right,hAff0,zero_add] at he
  let v : Index → Point := u ∘ basisIndexEquiv.symm
  have hv : Tendsto v cofinite (𝓝 0) := hu.comp basisIndexEquiv.symm.injective.tendsto_cofinite
  have hV : S.ContactFeasible v := by
    intro i j hij
    let p := basisIndexEquiv.symm i
    let q := basisIndexEquiv.symm j
    have hp : S.basisCenter p=S.center i := by
      rw [← center_basisIndexEquiv,show basisIndexEquiv p=i from basisIndexEquiv.apply_symm_apply i]
    have hq : S.basisCenter q=S.center j := by
      rw [← center_basisIndexEquiv,show basisIndexEquiv q=j from basisIndexEquiv.apply_symm_apply j]
    have h := hPure p q (by rwa [hp,hq,← distSq_as_difference])
    rwa [hp,hq] at h
  have hV0 := S.cofinite_velocity_rigid v hv hV
  refine ⟨hSkew,?_⟩
  funext x
  have h := congrFun hV0 (basisIndexEquiv x)
  simpa only [v,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using h

#print axioms Stacking.affine_velocity_rigid_of_vanishing

end
end TSStack
