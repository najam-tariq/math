import NT.MathematicalPhysics.ExternalPotentials.PairingGraphCodes
import NT.MathematicalPhysics.ExternalPotentials.MixedMoment
import Mathlib.Data.Fintype.Perm

namespace KontsevichExternal

open KontsevichPotential
open scoped NNReal BigOperators

noncomputable section

def inversePairFactor (x y : ℂ) : ℂ := 2*x*y/(x+y)

theorem inversePrecision_positive {n : ℕ} (lam : Fin n → ℝ≥0) {i : Fin n}
    (h : 0<lam i) : ∃ v : ℝ, 0<v ∧ inversePrecision lam i=(v:ℂ) := by
  refine ⟨(lam i : ℝ)⁻¹,inv_pos.mpr (by exact_mod_cast h),?_⟩
  simp [inversePrecision]

theorem entryCovariance_inversePair {n : ℕ} (lam : Fin n → ℝ≥0) (h : ∀ i, 0<lam i)
    (i j : Fin n) :
    entryCovariance lam i j=inversePairFactor (inversePrecision lam i) (inversePrecision lam j) := by
  have hiR : (0:ℝ)<(lam i:ℝ) := by exact_mod_cast h i
  have hjR : (0:ℝ)<(lam j:ℝ) := by exact_mod_cast h j
  have hi : ((lam i:ℝ):ℂ)≠0 := by exact_mod_cast hiR.ne'
  have hj : ((lam j:ℝ):ℂ)≠0 := by exact_mod_cast hjR.ne'
  have hs : ((lam i:ℝ):ℂ)+((lam j:ℝ):ℂ)≠0 := by exact_mod_cast (add_pos hiR hjR).ne'
  have ht : (((lam i:ℝ):ℂ))⁻¹+(((lam j:ℝ):ℂ))⁻¹≠0 := by
    exact_mod_cast (add_pos (inv_pos.mpr hiR) (inv_pos.mpr hjR)).ne'
  unfold inversePairFactor inversePrecision entryCovariance
  field_simp
  ring_nf
  rw [← add_mul,mul_inv_cancel₀ hs]

theorem inversePairFactor_self {x : ℂ} (hx : x≠0) : inversePairFactor x x=x := by
  unfold inversePairFactor
  have h : x+x≠0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hx
  field_simp
  ring

private def labelPermutationEquiv {s n : ℕ} (σ : Equiv.Perm (Fin s)) :
    (Fin s → Fin n) ≃ (Fin s → Fin n) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv := by intro z; funext i; simp
  right_inv := by intro z; funext i; simp

/-- Each permutation of the face labels is a bijection on all matrix-index
assignments, so averaging over all permutations preserves the graph sum. -/
theorem sum_over_permuted_faces {s n : ℕ} (F : (Fin s → Fin n) → ℂ) :
    (∑ z : Fin s → Fin n, ∑ σ : Equiv.Perm (Fin s), F (z ∘ σ)) =
      (s.factorial:ℂ)*(∑ z : Fin s → Fin n, F z) := by
  rw [Finset.sum_comm]
  have he (σ : Equiv.Perm (Fin s)) :
      (∑ z : Fin s → Fin n, F (z ∘ σ))=∑ z : Fin s → Fin n, F z :=
    (labelPermutationEquiv σ).sum_comp F
  simp_rw [he]
  simp [Fintype.card_perm]

theorem sum_face_monomial {s n : ℕ} (lam : Fin n → ℝ≥0) (powers : Fin s → ℕ) :
    (∑ z : Fin s → Fin n, ∏ i, inversePrecision lam (z i) ^ (powers i)) =
      ∏ i, inverseTrace lam (powers i) := by
  unfold inverseTrace
  exact (Fintype.prod_sum (fun (i : Fin s) (j : Fin n) => inversePrecision lam j ^ powers i)).symm

/-- The single-vertex covariance graph contributes p₅, before its
checked multiplicity of 165 in the enumeration. -/
theorem graphPartition_one_face {n : ℕ} (lam : Fin n → ℝ≥0) (h : ∀ i, 0<lam i) :
    graphPartition lam 0 = inverseTrace lam 5 := by
  unfold graphPartition inverseTrace
  have hh : graphSize 0=1 := by decide
  let zero : Fin (graphSize 0) := ⟨0,graphSize_pos 0⟩
  calc
    _ = ∑ z : Fin (graphSize 0) → Fin n, inversePrecision lam (z zero)^5 := by
      apply Finset.sum_congr rfl
      intro z _
      have he : graphEdgeValue (graphSize_pos 0) lam z 0=inversePrecision lam (z zero) := by
        change entryCovariance lam (z zero) (z zero)=_
        rw [entryCovariance_inversePair lam h,inversePairFactor_self]
        obtain ⟨v,hv,he⟩ := inversePrecision_positive lam (h (z zero))
        rw [he]
        exact_mod_cast hv.ne'
      simp only [graphShape,List.getElem?_cons_zero,Option.getD_some,List.map_cons,
        List.map_nil,List.prod_cons,List.prod_nil,he]
      ring
    _ = _ := by
      haveI : Unique (Fin (graphSize 0)) := hh ▸ inferInstanceAs (Unique (Fin 1))
      have he := (Equiv.funUnique (Fin (graphSize 0)) (Fin n)).sum_comp
        (fun i => inversePrecision lam i ^ 5)
      change (∑ z : Fin (graphSize 0) → Fin n, inversePrecision lam (z default)^5) = _ at he
      rwa [show (default : Fin (graphSize 0)) = zero from Subsingleton.elim _ _] at he

#print axioms graphPartition_one_face
#print axioms entryCovariance_inversePair
#print axioms sum_over_permuted_faces
#print axioms sum_face_monomial

end
end KontsevichExternal
