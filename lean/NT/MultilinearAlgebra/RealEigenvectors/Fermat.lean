import NT.MultilinearAlgebra.RealEigenvectors.Derivative

open Finset
open scoped BigOperators

namespace Qi

noncomputable def fermat {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, x i^(k+1)

noncomputable def quotient {k n : ℕ} (A : RealTensor (k+1) n) (x : Fin n → ℝ) : ℝ :=
  formValue A x/fermat k x

theorem formValue_euler {k n : ℕ} (A : RealTensor (k+1) n) (x : Fin n → ℝ) :
    formValue A x = ∑ i, x i*contraction ℝ A x i := by
  let E := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
  unfold formValue
  have he : (∑ a : Fin n × (Fin k → Fin n),
      A (Fin.cons a.1 a.2) * ∏ t, x (Fin.cons (α := fun _ : Fin (k+1) => Fin n) a.1 a.2 t)) =
      ∑ j : Fin (k+1) → Fin n, A j * ∏ t, x (j t) :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [← he,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  unfold contraction
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Algebra.algebraMap_self_apply]
  ring

theorem fermat_pos {k n : ℕ} {x : Fin n → ℝ} (he : Even (k+1)) (hx : x ≠ 0) :
    0 < fermat k x := by
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hn
  apply Finset.sum_pos' (fun j _ => he.pow_nonneg (x j))
  refine ⟨i,mem_univ i,?_⟩
  exact lt_of_le_of_ne (he.pow_nonneg (x i)) (pow_ne_zero _ hi).symm

theorem derivative_fermat {k n : ℕ} (x v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => fermat k (fun i => x i+t*v i))
      ((k+1 : ℕ)*(∑ i, x i^k*v i)) 0 := by
  have h (i : Fin n) : HasDerivAt (fun t : ℝ => (x i+t*v i)^(k+1))
      ((k+1 : ℕ)*x i^k*v i) 0 := by
    have he := (hasDerivAt_const (0:ℝ) (x i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (v i))
    change HasDerivAt (fun t : ℝ => x i+t*v i) (0+1*v i) 0 at he
    simpa only [zero_mul,add_zero,zero_add,one_mul,Nat.add_sub_cancel] using he.pow (k+1)
  unfold fermat
  rw [mul_sum]
  simpa only [mul_assoc] using HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) (fun i _ => h i)

theorem derivative_quotient {k n : ℕ} {A : RealTensor (k+1) n} (hA : Supersymmetric A)
    (x v : Fin n → ℝ) (hD : fermat k x ≠ 0) :
    HasDerivAt (fun t : ℝ => quotient A (fun i => x i+t*v i))
      (((k+1 : ℕ)*(∑ i, contraction ℝ A x i*v i)*fermat k x -
        formValue A x*((k+1 : ℕ)*(∑ i, x i^k*v i)))/(fermat k x)^2) 0 := by
  have he : (fun i => x i+0*v i) = x := by simp
  simpa only [quotient,he] using
    (derivative_form hA x v).div (derivative_fermat (k := k) x v) (by rwa [he])

theorem formValue_of_eigenEq {k n : ℕ} {A : RealTensor (k+1) n} {x : Fin n → ℝ} {l : ℝ}
    (he : EigenEq ℝ A x l) : formValue A x = l*fermat k x := by
  rw [formValue_euler,fermat,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [he i,pow_succ]
  ring

/-- The stationary Fermat quotient is exactly Qi's H-eigenvector condition,
without assuming a sphere chart. The eigenvalue is necessarily the quotient. -/
theorem eigen_iff_quotient_stationary {k n : ℕ} {A : RealTensor (k+1) n}
    (hA : Supersymmetric A) {x : Fin n → ℝ} (hD : fermat k x ≠ 0) :
    (∃ l : ℝ, EigenEq ℝ A x l) ↔
    ∀ v : Fin n → ℝ, HasDerivAt (fun t : ℝ => quotient A (fun i => x i+t*v i)) 0 0 := by
  constructor
  · rintro ⟨l,hl⟩ v
    have hd := derivative_quotient hA x v hD
    have he : (∑ i, contraction ℝ A x i*v i) = l * ∑ i, x i^k*v i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [hl i,mul_assoc]
    rw [formValue_of_eigenEq hl,he] at hd
    have hz : ((k+1 : ℕ)*(l*(∑ i, x i^k*v i))*fermat k x -
        l*fermat k x*((k+1 : ℕ)*(∑ i, x i^k*v i))) = (0 : ℝ) := by ring
    rwa [hz,zero_div] at hd
  · intro h
    refine ⟨quotient A x,?_⟩
    intro i
    classical
    let v (j : Fin n) : ℝ := if j=i then 1 else 0
    have hv (w : Fin n → ℝ) : ∑ j, w j*v j = w i := by
      simp [v,mul_ite]
    have ht := (derivative_quotient hA x v hD).unique (h v)
    rw [hv,hv] at ht
    have hn := (div_eq_zero_iff.mp ht).resolve_right (pow_ne_zero _ hD)
    have hm : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hz : (((k+1 : ℕ) : ℝ))*(contraction ℝ A x i*fermat k x-formValue A x*x i^k)=0 := by
      linear_combination hn
    have he := (mul_eq_zero.mp hz).resolve_left hm.ne'
    change contraction ℝ A x i = (formValue A x/fermat k x)*x i^k
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hD).mpr (sub_eq_zero.mp he)

/-- No extra normalization constraint is necessary for the quotient value
on a nonzero real vector when the order is even. -/
theorem h_eigenvector_iff {k n : ℕ} {A : RealTensor (k+1) n}
    (hA : Supersymmetric A) (he : Even (k+1)) {x : Fin n → ℝ} (hx : x ≠ 0) :
    Eigenvector ℝ A x ↔
      ∀ v : Fin n → ℝ, HasDerivAt (fun t : ℝ => quotient A (fun i => x i+t*v i)) 0 0 := by
  simpa only [Eigenvector,hx,ne_eq,not_false_eq_true,true_and] using
    eigen_iff_quotient_stationary hA (fermat_pos he hx).ne'

#print axioms h_eigenvector_iff

end Qi
