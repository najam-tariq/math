import Mathlib

open Finset

namespace GromovEntropy

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def curvatureAmount (v w : I → ℝ) : ℝ :=
  (∑ i, v i^2)*(∑ i,w i^2)-(∑ i,v i*w i)^2

theorem curvature_kernel_trivial [Nontrivial I] {v : I → ℝ}
    (h : ∀ w : I → ℝ, curvatureAmount v w = 0) : v=0 := by
  funext j
  obtain ⟨i,hij⟩ := exists_ne j
  let w : I → ℝ := Pi.single i 1
  have hh := h w
  have hf : ∀ k : I, (w k)^2 = if k=i then (1:ℝ) else 0 := by
    intro k; by_cases he : k=i <;> simp [w,he]
  have hg : ∀ k : I, v k * w k = if k=i then v i else 0 := by
    intro k; by_cases he : k=i <;> simp [w,he]
  simp only [curvatureAmount,hf,hg,sum_ite_eq',mem_univ,if_true,mul_one] at hh
  have hs : (∑ k ∈ univ.erase i, v k^2)=0 := by
    have hsplit := Finset.sum_erase_add (univ : Finset I) (fun k => v k^2) (mem_univ i)
    linarith
  have hle := Finset.single_le_sum (fun k (_ : k ∈ univ.erase i) => sq_nonneg (v k))
    (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
  rw [hs] at hle
  change v j = 0
  nlinarith only [hle]

/-- The two hyperbolic curvature forms have no common flat direction
in the sense of a vector with zero curvature against every partner. -/
theorem no_product_curvature_null
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (h : ∀ u : Fin 2 → ℝ, ∀ v : Fin 3 → ℝ,
      curvatureAmount x u + curvatureAmount y v = 0) :
    x=0 ∧ y=0 := by
  constructor
  · apply curvature_kernel_trivial
    intro u
    simpa [curvatureAmount] using h u 0
  · apply curvature_kernel_trivial
    intro v
    simpa [curvatureAmount] using h 0 v

#print axioms no_product_curvature_null
end
end GromovEntropy
