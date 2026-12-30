import NT.MultilinearAlgebra.RealEigenvectors.CorrectedConvergence

open Set Filter
open scoped Topology BigOperators

namespace Qi.RealConstruction

theorem correctedQuotient_scale {m : ℕ} (h : (correctedNumerator m).IsHomogeneous m)
    (x : R3) {r : ℝ} (hr : r ≠ 0) :
    correctedQuotient m (r • x)=correctedQuotient m x := by
  rw [correctedQuotient,correctedQuotient,eval_homogeneous_scale h,
    approximationDenominator_scale,mul_div_mul_left _ _ (pow_ne_zero _ hr)]

/-- A differentiable ray-invariant function has zero radial derivative. -/
theorem degreeZero_radial {f : R3 → ℝ} (hscale : ∀ x (r : ℝ), r ≠ 0 → f (r • x)=f x)
    {x : R3} (hd : DifferentiableAt ℝ f x) : fderiv ℝ f x x=0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • x) x 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const x).const_add x
  have ho : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • x) := by simpa using hd.hasFDerivAt
  have h := ho.comp_hasDerivAt 0 hl
  apply h.unique
  apply (hasDerivAt_const 0 (f x)).congr_of_eventuallyEq
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 1+t ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => 1+t) 0 := by fun_prop
    exact hc.eventually_ne (by norm_num)
  filter_upwards [hnear] with t ht
  have heq : x+t • x=(1+t) • x := by simp [add_smul]
  change f (x+t • x)=f x
  rw [heq,hscale _ _ ht]

theorem degreeZero_stationarity_scale {f : R3 → ℝ}
    (hscale : ∀ x (r : ℝ), r ≠ 0 → f (r • x)=f x)
    {x : R3} {r : ℝ} (hr : r ≠ 0)
    (hrx : DifferentiableAt ℝ f (r • x)) :
    fderiv ℝ f (r • x)=0 ↔ fderiv ℝ f x=0 := by
  let L : R3 →L[ℝ] R3 := r • ContinuousLinearMap.id ℝ R3
  have hL (y : R3) : L y=r • y := rfl
  have hcomp : f ∘ L=f := funext fun y => hscale y r hr
  have hfd : fderiv ℝ f x = (fderiv ℝ f (r • x)).comp L := by
    have h := fderiv_comp x (show DifferentiableAt ℝ f (L x) from hrx) L.differentiableAt
    rw [hcomp,L.fderiv,hL] at h
    exact h
  constructor
  · intro he
    rw [hfd,he,ContinuousLinearMap.zero_comp]
  · intro he
    ext v
    have h := congrArg (fun M : R3 →L[ℝ] ℝ => M v) (hfd.symm.trans he)
    simp only [ContinuousLinearMap.comp_apply,hL,map_smul,smul_eq_mul,
      ContinuousLinearMap.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left hr

private noncomputable def frame (i : Fin 3) : Option (Fin 2) → R3
  | none => planePoint i
  | some j => tangent i j

private theorem frame_ortho (i : Fin 3) (j k : Option (Fin 2)) :
    dot (frame i j) (frame i k)=(if j=k then 1 else 0) := by
  cases j <;> cases k
  · simp [frame,planePoint_unit]
  · simp [frame,tangent_perp]
  · rw [dot_comm]
    simp [frame,tangent_perp]
  · simp [frame,tangent_orthonormal]

private theorem dot_sum_r {ι : Type*} (s : Finset ι) (a : R3) (b : ι → R3) :
    dot a (∑ j ∈ s, b j)=∑ j ∈ s, dot a (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert j s hj ih => simp [Finset.sum_insert hj,dot_add_r,ih]

private theorem frame_independent (i : Fin 3) : LinearIndependent ℝ (frame i) := by
  rw [linearIndependent_iff']
  intro s f he j hj
  have h : dot (frame i j) (∑ t ∈ s, f t • frame i t)=0 := by rw [he]; simp [dot]
  rw [dot_sum_r] at h
  simpa only [dot_scale_r,frame_ortho,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    hj,if_true] using h

private theorem frame_span (i : Fin 3) : Submodule.span ℝ (range (frame i))=⊤ :=
  (frame_independent i).span_eq_top_of_card_eq_finrank' (by simp)

theorem zero_of_radial_and_tangent_basis (i : Fin 3) (D : R3 →L[ℝ] ℝ)
    (h₀ : D (planePoint i)=0) (h₁ : ∀ j, D (tangent i j)=0) : D=0 := by
  have hspan : Submodule.span ℝ (range (frame i)) ≤ LinearMap.ker D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | none => exact h₀
    | some j => exact h₁ j
  rw [frame_span] at hspan
  have hh := LinearMap.ker_eq_top.mp (top_unique hspan)
  ext y
  exact congrArg (fun f : R3 →ₗ[ℝ] ℝ => f y) hh

/-- All three prescribed vectors are actual ambient stationary points of
the corrected homogeneous quotient, not merely zeros of selected derivatives. -/
theorem correctedQuotient_centers_stationary :
    ∀ᶠ m in evenOrders, ∀ i : Fin 3, fderiv ℝ (correctedQuotient m) (planePoint i)=0 := by
  have hmHom := eventually_evenOrders.mpr (correctedNumerator_homogeneous.mono fun _ h _ => h)
  have hEven : ∀ᶠ m in evenOrders, Even m := eventually_evenOrders.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [hmHom,jetMatrix_det_ne_zero,hEven] with m hHom hdet hm i
  have hdiff := (correctedQuotient_smooth hm (planePoint_ne_zero i)).differentiableAt (by norm_num)
  apply zero_of_radial_and_tangent_basis
  · exact degreeZero_radial (fun x _ hr => correctedQuotient_scale hHom x hr) hdiff
  · intro j
    have he := jets_eq_fderiv (f := correctedQuotient m) (i,j) hdiff
    rw [correctedQuotient_jets_zero hm hdet] at he
    exact he.symm

#print axioms degreeZero_stationarity_scale
#print axioms correctedQuotient_centers_stationary

end Qi.RealConstruction
