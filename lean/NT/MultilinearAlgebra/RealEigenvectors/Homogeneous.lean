import NT.MultilinearAlgebra.RealEigenvectors.Statement

open Finset MvPolynomial
open scoped BigOperators

namespace Qi

abbrev Forms (n : ℕ) := MvPolynomial (Fin n) ℝ

noncomputable def monomialIndex {m n : ℕ} (j : Fin m → Fin n) : Fin n →₀ ℕ :=
  ∑ s, Finsupp.single (j s) 1

theorem monomialIndex_apply {m n : ℕ} (j : Fin m → Fin n) (i : Fin n) :
    monomialIndex j i = ∑ s, if j s=i then 1 else 0 := by
  classical
  simp [monomialIndex,Finsupp.sum_apply,Finsupp.single_apply]

theorem monomialIndex_perm {m n : ℕ} (p : Equiv.Perm (Fin m)) (j : Fin m → Fin n) :
    monomialIndex (j ∘ p) = monomialIndex j := by
  unfold monomialIndex
  exact Fintype.sum_equiv p _ _ (fun _ => rfl)

theorem monomialIndex_onto {m n : ℕ} (a : Fin n →₀ ℕ)
    (ha : (∑ i : Fin n, a i) = m) :
    ∃ j : Fin m → Fin n, monomialIndex j=a := by
  classical
  let T := Σ i : Fin n, Fin (a i)
  have hc : Fintype.card (Fin m) = Fintype.card T := by
    simp only [T,Fintype.card_fin,Fintype.card_sigma]
    exact ha.symm
  let E : Fin m ≃ T := Fintype.equivOfCardEq hc
  refine ⟨fun s => (E s).1,?_⟩
  ext i
  rw [monomialIndex_apply]
  have he : (∑ s : Fin m, if (E s).1=i then (1 : ℕ) else 0) =
      ∑ z : T, if z.1=i then 1 else 0 :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [he]
  change (∑ z : Σ j : Fin n, Fin (a j), if z.1=i then (1 : ℕ) else 0) = _
  rw [Fintype.sum_sigma]
  have hs (j : Fin n) :
      (∑ _z : Fin (a j), if j=i then (1 : ℕ) else 0) = if j=i then a j else 0 := by
    by_cases he : j=i <;> simp [he]
  simp_rw [hs]
  simp

/-- The homogeneous form of the input tensor, with all m slots included. -/
noncomputable def form {m n : ℕ} (A : RealTensor m n) : Forms n :=
  ∑ j, monomial (monomialIndex j) (A j)

/-- Counting a finite fibre, instead of assuming a closed expression for
its multinomial coefficient, gives the coefficient of each tensor entry. -/
noncomputable def fibre {m n : ℕ} (a : Fin n →₀ ℕ) : Finset (Fin m → Fin n) := by
  classical
  exact univ.filter fun j => monomialIndex j=a

noncomputable def fromForm {m n : ℕ} (f : Forms n) : RealTensor m n :=
  fun j => f.coeff (monomialIndex j) / ((fibre (m := m) (monomialIndex j)).card : ℝ)

theorem fromForm_symmetric {m n : ℕ} (f : Forms n) : Supersymmetric (fromForm (m := m) f) := by
  intro p j
  unfold fromForm
  rw [monomialIndex_perm]

/-- Exact inverse direction for homogeneous polynomials, with the
degree stated on monomial exponents. -/
theorem form_fromForm {m n : ℕ} (f : Forms n)
    (hf : ∀ a, f.coeff a ≠ 0 → (∑ i : Fin n, a i)=m) :
    form (fromForm (m := m) f)=f := by
  classical
  ext a
  unfold form
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  change (∑ j : Fin m → Fin n,
    if monomialIndex j=a then fromForm f j else 0) = _
  rw [← Finset.sum_filter]
  change (∑ j ∈ fibre (m := m) a, fromForm f j)=_
  have he : (∑ j ∈ fibre (m := m) a, fromForm f j) =
      ∑ _j ∈ fibre (m := m) a, f.coeff a/((fibre (m := m) a).card : ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hh : monomialIndex j=a := (mem_filter.mp hj).2
    unfold fromForm
    rw [hh]
  rw [he,sum_const,nsmul_eq_mul]
  by_cases hz : f.coeff a=0
  · simp [hz]
  · obtain ⟨j,hj⟩ := monomialIndex_onto a (hf a hz)
    have hmem : j ∈ fibre (m := m) a := mem_filter.mpr ⟨mem_univ _,hj⟩
    have hn : (0 : ℝ) < ((fibre (m := m) a).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨j,hmem⟩)
    field_simp [hn.ne']

#print axioms form_fromForm

end Qi
