import NT.MultilinearAlgebra.RealEigenvectors.Homogeneous

open Finset MvPolynomial
open scoped BigOperators

namespace Qi

noncomputable def formValue {m n : ℕ} (A : RealTensor m n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m → Fin n, A j * ∏ s, x (j s)

theorem eval_form {m n : ℕ} (A : RealTensor m n) (x : Fin n → ℝ) :
    MvPolynomial.eval x (form A) = formValue A x := by
  unfold form formValue
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [MvPolynomial.eval_monomial]
  congr 1
  have he (u : Finset (Fin m)) :
      (∑ s ∈ u, Finsupp.single (j s) (1 : ℕ)).prod (fun i a => x i^a) =
      ∏ s ∈ u, x (j s) := by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert t u ht ih =>
      rw [sum_insert ht,prod_insert ht,Finsupp.prod_add_index']
      · simp [ih]
      · intro i
        simp
      · intro i a b
        rw [pow_add]
  exact he _

private theorem prod_swap_erase {k n : ℕ} (x : Fin n → ℝ)
    (s : Fin (k+1)) (j : Fin (k+1) → Fin n) :
    (∏ t ∈ univ.erase 0, x (j (Equiv.swap 0 s t))) =
      ∏ t ∈ univ.erase s, x (j t) := by
  apply Finset.prod_equiv (Equiv.swap 0 s)
  · intro t
    simp only [mem_erase,mem_univ,and_true,ne_eq]
    rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
  · intro _ _
    rfl

def slotSum {k n : ℕ} (A : RealTensor (k+1) n) (x v : Fin n → ℝ) (s : Fin (k+1)) : ℝ :=
  ∑ j : Fin (k+1) → Fin n, A j * ((∏ t ∈ univ.erase s, x (j t))*v (j s))

theorem slotSum_eq {k n : ℕ} {A : RealTensor (k+1) n} (hA : Supersymmetric A)
    (x v : Fin n → ℝ) (s : Fin (k+1)) :
    slotSum A x v s=slotSum A x v 0 := by
  let σ : Equiv.Perm (Fin (k+1)) := Equiv.swap 0 s
  let e := Equiv.arrowCongr σ (Equiv.refl (Fin n))
  unfold slotSum
  symm
  apply Fintype.sum_equiv e.symm
  intro j
  change A j * ((∏ t ∈ univ.erase 0, x (j t))*v (j 0)) =
      A (j ∘ σ) * ((∏ t ∈ univ.erase s, x (j (σ t)))*v (j (σ s)))
  rw [hA]
  have he := prod_swap_erase x s (j ∘ σ)
  have hpoint (t : Fin (k+1)) : (j ∘ σ) (Equiv.swap 0 s t) = j t := by simp [σ]
  simp only [hpoint,Function.comp_apply] at he
  rw [he]
  simp [σ]

theorem prod_tail {k n : ℕ} (i : Fin n) (j : Fin k → Fin n) (x : Fin n → ℝ) :
    (∏ t ∈ (univ : Finset (Fin (k+1))).erase 0, x (Fin.cons (α := fun _ : Fin (k+1) => Fin n) i j t)) =
      ∏ t : Fin k, x (j t) := by
  have he : (univ : Finset (Fin (k+1))).erase 0 = univ.map (Fin.succEmb k) := by
    ext t
    refine Fin.cases ?_ (fun t => ?_) t
    · simp
    · simp
  rw [he,Finset.prod_map]
  simp

theorem slotSum_zero {k n : ℕ} (A : RealTensor (k+1) n) (x v : Fin n → ℝ) :
    slotSum A x v 0 = ∑ i, contraction ℝ A x i * v i := by
  let E := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
  unfold slotSum
  have he :
      (∑ a : Fin n × (Fin k → Fin n),
        A (Fin.cons a.1 a.2) * ((∏ t ∈ univ.erase 0, x (Fin.cons (α := fun _ : Fin (k+1) => Fin n) a.1 a.2 t))*v a.1)) =
      ∑ j : Fin (k+1) → Fin n, A j * ((∏ t ∈ univ.erase 0, x (j t))*v (j 0)) :=
    Fintype.sum_equiv E _ _ fun _ => rfl
  rw [← he,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [prod_tail,mul_assoc,contraction,Algebra.algebraMap_self_apply]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  ring

/-- The derivative computation underlying Qi's equation: all m tensor slots
contribute identically by supersymmetry. -/
theorem derivative_form {k n : ℕ} {A : RealTensor (k+1) n} (hA : Supersymmetric A)
    (x v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => formValue A (fun i => x i+t*v i))
      ((k+1 : ℕ)*(∑ i, contraction ℝ A x i*v i)) 0 := by
  have ht (j : Fin (k+1) → Fin n) :
      HasDerivAt (fun t : ℝ => A j*∏ s, (x (j s)+t*v (j s)))
        (∑ s : Fin (k+1), A j*((∏ t ∈ univ.erase s, x (j t))*v (j s))) 0 := by
    have hp : ∀ s : Fin (k+1), HasDerivAt (fun t : ℝ => x (j s)+t*v (j s)) (v (j s)) 0 := by
      intro s
      have he := (hasDerivAt_const (0:ℝ) (x (j s))).add
        ((hasDerivAt_id (0:ℝ)).mul_const (v (j s)))
      change HasDerivAt (fun t => x (j s)+t*v (j s)) (0+1*v (j s)) 0 at he
      simpa only [zero_add,one_mul] using he
    have hprod := HasDerivAt.fun_finset_prod (u := (univ : Finset (Fin (k+1))))
      (fun s _ => hp s)
    have hd := hprod.const_mul (A j)
    simpa only [Finset.prod_apply,smul_eq_mul,zero_mul,add_zero,Finset.mul_sum] using hd
  have H := HasDerivAt.fun_sum (u := (univ : Finset (Fin (k+1) → Fin n))) (fun j _ => ht j)
  have hsum : (∑ j : Fin (k+1) → Fin n, ∑ s : Fin (k+1),
      A j * ((∏ t ∈ univ.erase s, x (j t))*v (j s))) =
      (k+1 : ℕ)*(∑ i, contraction ℝ A x i*v i) := by
    rw [Finset.sum_comm]
    change (∑ s : Fin (k+1), slotSum A x v s) = _
    simp_rw [slotSum_eq hA x v,slotSum_zero]
    simp [nsmul_eq_mul]
  rw [hsum] at H
  exact H

#print axioms derivative_form

end Qi
