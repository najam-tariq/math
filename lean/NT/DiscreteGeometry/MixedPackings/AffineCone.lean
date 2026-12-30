import Mathlib

open Finset

namespace TSStack
noncomputable section

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The D₄ root tests for the uniform affine strain quadratic form.
The two entries are the evaluations on eᵢ+eⱼ and eᵢ−eⱼ for a symmetric matrix. -/
def RootCone (C : Mat4) : Prop :=
  ∀ i j : Fin 4, i≠j →
    0≤C i i+C j j+2*C i j ∧ 0≤C i i+C j j-2*C i j

def trace4 (C : Mat4) : ℝ := C 0 0+C 1 1+C 2 2+C 3 3

theorem rootCone_trace_bounds {C : Mat4} (h : RootCone C) :
    0≤trace4 C ∧ ∀ i j, |C i j|≤trace4 C := by
  have hp (i j : Fin 4) (hne : i≠j) : 0≤C i i+C j j := by
    obtain ⟨h₁,h₂⟩ := h i j hne
    linarith only [h₁,h₂]
  have h01 := hp 0 1 (by decide)
  have h02 := hp 0 2 (by decide)
  have h03 := hp 0 3 (by decide)
  have h12 := hp 1 2 (by decide)
  have h13 := hp 1 3 (by decide)
  have h23 := hp 2 3 (by decide)
  have h0 : 0 ≤ trace4 C := by
    unfold trace4
    linarith only [h01,h23]
  have hu (i j : Fin 4) (hne : i≠j) : C i i+C j j≤trace4 C := by
    fin_cases i <;> fin_cases j <;> (try exact (hne rfl).elim) <;> simp only [trace4] <;>
      first
      | change C 0 0+C 1 1 ≤ _; linarith only [h23]
      | change C 0 0+C 2 2 ≤ _; linarith only [h13]
      | change C 0 0+C 3 3 ≤ _; linarith only [h12]
      | change C 1 1+C 0 0 ≤ _; linarith only [h23]
      | change C 1 1+C 2 2 ≤ _; linarith only [h03]
      | change C 1 1+C 3 3 ≤ _; linarith only [h02]
      | change C 2 2+C 0 0 ≤ _; linarith only [h13]
      | change C 2 2+C 1 1 ≤ _; linarith only [h03]
      | change C 2 2+C 3 3 ≤ _; linarith only [h01]
      | change C 3 3+C 0 0 ≤ _; linarith only [h12]
      | change C 3 3+C 1 1 ≤ _; linarith only [h02]
      | change C 3 3+C 2 2 ≤ _; linarith only [h01]
  have hd (i : Fin 4) : |C i i|≤trace4 C := by
    have u01 := hu 0 1 (by decide)
    have u02 := hu 0 2 (by decide)
    have u03 := hu 0 3 (by decide)
    have u12 := hu 1 2 (by decide)
    have u13 := hu 1 3 (by decide)
    have u23 := hu 2 3 (by decide)
    fin_cases i
    · change |C 0 0|≤trace4 C
      exact abs_le.mpr ⟨by linarith only [h01,h02,u12,h0],by linarith only [u01,u02,h12]⟩
    · change |C 1 1|≤trace4 C
      exact abs_le.mpr ⟨by linarith only [h01,h12,u02,h0],by linarith only [u01,u12,h02]⟩
    · change |C 2 2|≤trace4 C
      exact abs_le.mpr ⟨by linarith only [h02,h12,u01,h0],by linarith only [u02,u12,h01]⟩
    · change |C 3 3|≤trace4 C
      exact abs_le.mpr ⟨by linarith only [h03,h13,u01,h0],by linarith only [u03,u13,h01]⟩
  refine ⟨h0,fun i j => ?_⟩
  by_cases he : i=j
  · simpa [he] using hd j
  · obtain ⟨h₁,h₂⟩ := h i j he
    have hb := hu i j he
    exact abs_le.mpr ⟨by linarith only [h₁,hb,h0],by linarith only [h₂,hb,h0]⟩

theorem rootCone_trace_eq_zero {C : Mat4} (h : RootCone C) :
    trace4 C=0 ↔ C=0 := by
  constructor
  · intro he
    ext i j
    have h := (rootCone_trace_bounds h).2 i j
    rw [he] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · rintro rfl
    simp [trace4]

/-- A nonzero admissible affine first-order strain has strictly
positive trace. The bound is entrywise and does not require a
compactness argument for this cone. -/
theorem rootCone_positive_trace {C : Mat4} (h : RootCone C) (hne : C≠0) :
    0<trace4 C :=
  (rootCone_trace_bounds h).1.lt_of_ne (fun h0 => hne ((rootCone_trace_eq_zero h).mp h0.symm))

#print axioms rootCone_trace_bounds
#print axioms rootCone_positive_trace

end
end TSStack
