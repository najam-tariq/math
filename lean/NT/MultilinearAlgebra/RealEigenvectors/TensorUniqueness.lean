import NT.MultilinearAlgebra.RealEigenvectors.Homogeneous

open Finset MvPolynomial
open scoped BigOperators

namespace Qi

theorem monomialIndex_orbit {m n : ℕ} {j l : Fin m → Fin n} (h : monomialIndex j=monomialIndex l) :
    ∃ p : Equiv.Perm (Fin m), l ∘ p=j := by
  classical
  have hsize (v : Fin m → Fin n) (i : Fin n) :
      Fintype.card {t // v t=i} = monomialIndex v i := by
    rw [Fintype.card_subtype,monomialIndex_apply,Finset.sum_boole]
    simp
  let E (i : Fin n) : {t // j t=i} ≃ {t // l t=i} :=
    Fintype.equivOfCardEq (by rw [hsize,hsize,h])
  refine ⟨Equiv.ofFiberEquiv E,?_⟩
  funext t
  exact Equiv.ofFiberEquiv_map E t

/-- Dividing by the monomial fibre count is also a left inverse on symmetric
tensors, so the archive's symmetric tensor associated to its form is unique. -/
theorem fromForm_form {m n : ℕ} {A : RealTensor m n} (hA : Supersymmetric A) :
    fromForm (m := m) (form A)=A := by
  classical
  funext j
  let a := monomialIndex j
  have hj : j ∈ fibre (m := m) a := by simp [fibre,a]
  have hcard : (0:ℝ) < ((fibre (m := m) a).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨j,hj⟩)
  have hc : (form A).coeff a = ∑ l ∈ fibre (m := m) a, A l := by
    unfold form fibre
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_filter]
  have he : (∑ l ∈ fibre (m := m) a, A l) = ∑ _l ∈ fibre (m := m) a, A j := by
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : monomialIndex l=monomialIndex j := (mem_filter.mp hl).2
    obtain ⟨p,hp⟩ := monomialIndex_orbit hl'.symm
    exact (hA p l).symm.trans (congrArg A hp)
  change (form A).coeff a / ((fibre (m := m) a).card:ℝ)=A j
  rw [hc,he,sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hcard.ne'

theorem symmetric_form_injective {m n : ℕ} {A B : RealTensor m n}
    (hA : Supersymmetric A) (hB : Supersymmetric B) (h : form A=form B) : A=B := by
  rw [← fromForm_form hA,← fromForm_form hB,h]

#print axioms symmetric_form_injective

end Qi
