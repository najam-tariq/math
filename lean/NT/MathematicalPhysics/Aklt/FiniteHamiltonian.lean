import NT.MathematicalPhysics.Aklt.FiniteBondAssembly

open Finset Complex MvPolynomial
open scoped BigOperators Matrix

namespace AKLT.FiniteTensor

open SpinCasimir ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The actual finite AKLT sum of identical maximal-spin bond
projectors, written in the full computational basis. -/
noncomputable def finiteHamiltonian (E : Finset (Bond V)) (z : ℕ) :
    Matrix (RawWord V z) (RawWord V z) ℂ := ∑ e ∈ E, fullBondMatrix e z

theorem fullBondMatrix_preserves_local (e : Bond V) {z : ℕ} (ψ : State V z)
    (hψ : LocalSymmetry ψ) : LocalSymmetry (fullBondMatrix e z *ᵥ ψ) := by
  apply (localSymmetry_iff_counts _).mpr
  intro u w h
  have hs : sectionState e ψ (outside e u) = sectionState e ψ (outside e w) :=
    spectators_count_constant e hψ _ _ (fun v => congrFun h v)
  have hp : downCount (pair e u)=downCount (pair e w) := by
    rw [pair_downCount,pair_downCount,congrFun h e.lo,congrFun h e.hi]
  have hs' (x : RawWord V z) : (fullBondMatrix e z *ᵥ ψ) x =
      (maxSpinProjector *ᵥ sectionState e ψ (outside e x)) (pair e x) := by
    simpa only [glue_split] using fullBondMatrix_mulVec e ψ (outside e x) (pair e x)
  rw [hs',hs',hs]
  exact (maximum_sector_iff_downCount _).mp (maxSpinProjector_range _) _ _ hp

theorem finiteHamiltonian_preserves_local (E : Finset (Bond V)) {z : ℕ} (ψ : State V z)
    (hψ : LocalSymmetry ψ) : LocalSymmetry (finiteHamiltonian E z *ᵥ ψ) := by
  rw [finiteHamiltonian,Matrix.sum_mulVec]
  apply (localSymmetry_iff_counts _).mpr
  intro u w h
  simp only [sum_apply]
  exact sum_congr rfl (fun e _ =>
    (localSymmetry_iff_counts _).mp (fullBondMatrix_preserves_local e ψ hψ) u w h)

private theorem dot_star_self_re {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, normSq (x i) := by
  simp only [dotProduct,Complex.re_sum,Pi.star_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,congrFun Complex.star_def (x i),Complex.mul_conj,ofReal_re]

theorem fullBondMatrix_energy (e : Bond V) {z : ℕ} (ψ : State V z) :
    (star ψ ⬝ᵥ (fullBondMatrix e z *ᵥ ψ)).re =
      ∑ w, normSq ((fullBondMatrix e z *ᵥ ψ) w) := by
  rw [←dot_star_self_re]
  congr 1
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    fullBondMatrix_hermitian,fullBondMatrix_idempotent]

theorem finiteHamiltonian_energy (E : Finset (Bond V)) {z : ℕ} (ψ : State V z) :
    (star ψ ⬝ᵥ (finiteHamiltonian E z *ᵥ ψ)).re =
      ∑ e ∈ E, ∑ w, normSq ((fullBondMatrix e z *ᵥ ψ) w) := by
  rw [finiteHamiltonian,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]
  exact sum_congr rfl (fun e _ => fullBondMatrix_energy e ψ)

theorem finiteHamiltonian_nonnegative (E : Finset (Bond V)) {z : ℕ} (ψ : State V z) :
    0 ≤ (star ψ ⬝ᵥ (finiteHamiltonian E z *ᵥ ψ)).re := by
  rw [finiteHamiltonian_energy]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => normSq_nonneg _))

/-- No cancellation between positive projector terms: the kernel
of the literal quantum Hamiltonian is the common bond kernel. -/
theorem finiteHamiltonian_kernel_iff (E : Finset (Bond V)) {z : ℕ} (ψ : State V z) :
    finiteHamiltonian E z *ᵥ ψ=0 ↔ ∀ e ∈ E, fullBondMatrix e z *ᵥ ψ=0 := by
  constructor
  · intro h e he
    have hz := finiteHamiltonian_energy E ψ
    simp only [h,dotProduct_zero,zero_re] at hz
    have he' := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sum_nonneg (fun _ _ => normSq_nonneg _))).mp hz.symm e he
    funext w
    have hw := (sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)).mp he' w (mem_univ _)
    exact normSq_eq_zero.mp hw
  · intro h
    rw [finiteHamiltonian,Matrix.sum_mulVec]
    exact sum_eq_zero h

/-- A nonzero state of the full finite physical spin tensor is
annihilated by the Hamiltonian exactly when its actual polynomial
equals the full product of the edge singlets times a boundary form.
The quotient degree and absent bulk variables are part of the claim. -/
theorem finiteHamiltonian_kernel_boundary (E : Finset (Bond V)) {z : ℕ} (ψ : State V z)
    (hs : LocalSymmetry ψ) (hψ : ψ≠0) :
    finiteHamiltonian E z *ᵥ ψ=0 ↔
      ∃ Q : SpinPoly V ℂ, tensorForm z ψ = bondProduct ℂ E * Q ∧
        (∀ v, internalDegree E v ≤ z ∧
          IsWeightedHomogeneous (siteWeight v) Q (z-internalDegree E v)) ∧
        (∀ v, internalDegree E v = z → ∀ b : Bool, (v,b) ∉ Q.vars) := by
  have hform : tensorForm z ψ ≠ 0 :=
    fun he => hψ ((tensorForm_zero_iff ψ hs).mp he)
  rw [finiteHamiltonian_kernel_iff]
  simp_rw [fullBondMatrix_kernel_iff_diagonal _ ψ hs]
  exact common_diagonal_kernel E (tensorForm z ψ) hform (tensorForm_site_degree ψ)

/-- The pointwise physical coherent amplitude of a nonzero
Hamiltonian-kernel tensor factors into the staggered bond weights and
a boundary-only quotient. This uses the actual quantum projector on
every edge; resolution of identity is not used in this theorem. -/
theorem finiteHamiltonian_boundary_amplitude (E : Finset (Bond V)) {z : ℕ} (ψ : State V z)
    (hs : LocalSymmetry ψ) (hψ : ψ≠0) (hker : finiteHamiltonian E z *ᵥ ψ=0)
    (ε : V → ℝ) (hε : ∀ e ∈ E, ε e.lo*ε e.hi = -1) :
    ∃ Q : SpinPoly V ℂ, tensorForm z ψ = bondProduct ℂ E * Q ∧
      (∀ x y : V → Spinor, (∀ v, internalDegree E v ≠ z → x v=y v) →
        spinorEval x Q=spinorEval y Q) ∧
      ∀ x : V → Spinor, (∀ v, (x v).mass=1) →
        normSq (spinorEval x (tensorForm z ψ)) =
          normSq (spinorEval x Q)*∏ e ∈ E,
            (1+dot (staggeredDirection ε x e.lo) (staggeredDirection ε x e.hi))/2 := by
  have hform : tensorForm z ψ ≠ 0 :=
    fun he => hψ ((tensorForm_zero_iff ψ hs).mp he)
  have hdiag (e : Bond V) (he : e ∈ E) : bondDiagonal e (tensorForm z ψ)=0 :=
    (fullBondMatrix_kernel_iff_diagonal e ψ hs).mp ((finiteHamiltonian_kernel_iff E ψ).mp hker e he)
  exact diagonal_kernel_boundary_weight E z (tensorForm z ψ) hform (tensorForm_site_degree ψ)
    hdiag ε hε

/-- Fill every unmatched spin-half factor using one fixed spinor.
This is sufficient for existence of a nonzero open-box VBS vector. -/
noncomputable def boundaryMonomial (E : Finset (Bond V)) (z : ℕ) : SpinPoly V ℂ :=
  ∏ v, X (v,true)^(z-internalDegree E v)

theorem boundaryMonomial_degree (E : Finset (Bond V)) (z : ℕ) (v : V) :
    IsWeightedHomogeneous (siteWeight v) (boundaryMonomial E z) (z-internalDegree E v) := by
  classical
  let n (u : V) := if u=v then z-internalDegree E v else 0
  have hn : (∑ u, n u) = z-internalDegree E v := by simp [n]
  have hp (u : V) :
      IsWeightedHomogeneous (siteWeight v) (X (u,true)^(z-internalDegree E u) : SpinPoly V ℂ)
        (n u) := by
    have he := (isWeightedHomogeneous_X ℂ (siteWeight v) (u,true)).pow (z-internalDegree E u)
    by_cases h : u=v <;> simpa [n,siteWeight,h] using he
  have hprod := IsWeightedHomogeneous.prod univ
    (fun u => (X (u,true)^(z-internalDegree E u) : SpinPoly V ℂ)) n (fun u _ => hp u)
  simpa only [hn,boundaryMonomial] using hprod

/-- Every finite physical graph whose degree is at most z admits a
nonzero locally symmetric vector killed by its actual AKLT
Hamiltonian, with the literal valence-bond product. -/
theorem finite_vbs_exists (E : Finset (Bond V)) (z : ℕ) (hd : ∀ v, internalDegree E v ≤ z) :
    ∃ ψ : State V z, ψ≠0 ∧ LocalSymmetry ψ ∧ finiteHamiltonian E z *ᵥ ψ=0 ∧
      tensorForm z ψ=bondProduct ℂ E*boundaryMonomial E z := by
  let P := bondProduct ℂ E*boundaryMonomial E z
  have hp : ∀ v, IsWeightedHomogeneous (siteWeight v) P z := by
    intro v
    have h := (bondProduct_site_degree ℂ E v).mul (boundaryMonomial_degree E z v)
    simpa only [P,Nat.add_sub_of_le (hd v)] using h
  have hP₀ : P≠0 := mul_ne_zero (bondProduct_ne_zero ℂ E)
    (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (X_ne_zero _)))
  obtain ⟨ψ,hs,hP⟩ := tensorForm_surjective z P hp
  have hψ₀ : ψ≠0 := by
    rintro rfl
    exact hP₀ (hP.symm.trans (by simp [tensorForm]))
  refine ⟨ψ,hψ₀,hs,?_,hP⟩
  apply (finiteHamiltonian_kernel_iff E ψ).mpr
  intro e he
  apply (fullBondMatrix_kernel_iff_singlet e ψ hs).mpr
  rw [hP]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ he) _

theorem finiteHamiltonian_hermitian (E : Finset (Bond V)) (z : ℕ) :
    (finiteHamiltonian E z)ᴴ = finiteHamiltonian E z := by
  simp only [finiteHamiltonian,Matrix.conjTranspose_sum,fullBondMatrix_hermitian]

/-- The finite VBS witness can be taken to be a unit vector in the
orthonormal computational basis. This is the state required for a
finite-region replacement operation. -/
theorem finite_vbs_unit_exists (E : Finset (Bond V)) (z : ℕ) (hd : ∀ v, internalDegree E v ≤ z) :
    ∃ ψ : State V z, LocalSymmetry ψ ∧ finiteHamiltonian E z *ᵥ ψ=0 ∧
      ∑ w, normSq (ψ w)=1 := by
  classical
  obtain ⟨ψ,hψ,hs,hH,_⟩ := finite_vbs_exists E z hd
  let N := ∑ w, normSq (ψ w)
  have hN : 0<N := by
    obtain ⟨w,hw⟩ : ∃ w, ψ w≠0 := by
      by_contra! h
      exact hψ (funext h)
    exact sum_pos' (fun _ _ => normSq_nonneg _)
      ⟨w,mem_univ _,normSq_pos.mpr hw⟩
  let c : ℂ := (Real.sqrt N : ℂ)⁻¹
  let ξ : State V z := c • ψ
  refine ⟨ξ,?_,?_,?_⟩
  · intro w v i j
    change c*ψ (Function.update w v (exchange i j (w v)))=c*ψ w
    rw [hs w v i j]
  · change finiteHamiltonian E z *ᵥ (c • ψ)=0
    rw [Matrix.mulVec_smul,hH,smul_zero]
  · calc
      (∑ w, normSq (ξ w)) = normSq c*N := by
        simp only [ξ,Pi.smul_apply,smul_eq_mul,normSq_mul,←mul_sum,N]
      _ = 1 := by
        dsimp [c]
        rw [normSq_inv,normSq_ofReal,Real.mul_self_sqrt hN.le,inv_mul_cancel₀ hN.ne']

#print axioms finiteHamiltonian_preserves_local
#print axioms finiteHamiltonian_energy
#print axioms finiteHamiltonian_kernel_iff
#print axioms finiteHamiltonian_kernel_boundary
#print axioms finiteHamiltonian_boundary_amplitude
#print axioms finite_vbs_exists
#print axioms finiteHamiltonian_hermitian
#print axioms finite_vbs_unit_exists

end AKLT.FiniteTensor
