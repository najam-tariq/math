import NT.GeometryAndTopology.LengthContinuation.MatrixPath

namespace FGLength

open Matrix
open scoped MatrixGroups

noncomputable section

def frameVector (C : SLC) : Fin 2 → ℂ :=
  ![C.val 0 1, -(C.val 0 0+1)]

theorem peripheral_nilpotent (C : SLC) (ht : trace C.val=-2) :
    (C.val+1)^2=0 := by
  have hd : det C.val=1 := C.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at ht
  have hδ : C.val 1 1 = -2-C.val 0 0 := by linear_combination ht
  rw [hδ] at hd
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,hδ] <;>
      first | solve | ring | linear_combination -hd

theorem peripheral_eigenvalue (C : SLC) (ht : trace C.val=-2)
    {x : Fin 2 → ℂ} (hx : x ≠ 0) {c : ℂ} (hC : C.val.mulVec x=c • x) :
    c = -1 := by
  let D := C.val+1
  have hD : D.mulVec x=(c+1) • x := by
    unfold D
    rw [add_mulVec,one_mulVec,hC,add_smul,one_smul]
  have hDD : D*D=0 := by simpa only [D,pow_two] using peripheral_nilpotent C ht
  have hz : (((c+1)*(c+1)) : ℂ) • x=0 := by
    have he : D.mulVec (D.mulVec x) = 0 := by rw [mulVec_mulVec,hDD,zero_mulVec]
    calc
      _ = D.mulVec ((c+1) • x) := by rw [mulVec_smul,hD,smul_smul]
      _ = 0 := by rwa [hD] at he
  rcases smul_eq_zero.mp hz with h|h
  · have hu : c+1=0 := (mul_eq_zero.mp h).elim id id
    linear_combination hu
  · exact (hx h).elim

theorem frameVector_ne (C : SLC) (hb : C.val 0 1≠0) : frameVector C≠0 := by
  intro h
  have he := congrFun h 0
  exact hb (by simpa [frameVector] using he)

theorem frameVector_eigen (C : SLC) (ht : trace C.val=-2) :
    C.val.mulVec (frameVector C)=(-1:ℂ) • frameVector C := by
  have hd : det C.val=1 := C.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at ht
  have hδ : C.val 1 1 = -2-C.val 0 0 := by linear_combination ht
  rw [hδ] at hd
  funext i
  fin_cases i <;>
    simp [frameVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,hδ] <;>
      first | solve | ring | linear_combination -hd

theorem peripheral_frame_unique (C : SLC) (ht : trace C.val=-2) (hb : C.val 0 1≠0)
    (x : Fin 2→ℂ) (c : ℂ) (hC : C.val.mulVec x = c • x) :
    ∃ k : ℂ, x=k • frameVector C := by
  by_cases hx : x=0
  · exact ⟨0,by simp [hx]⟩
  have hc := peripheral_eigenvalue C ht hx hC
  rw [hc] at hC
  have h₀ := congrFun hC 0
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply] at h₀
  refine ⟨x 0 / C.val 0 1, ?_⟩
  funext i
  fin_cases i
  · simp [frameVector,Pi.smul_apply,div_mul_cancel₀ _ hb]
  · simp [frameVector,Pi.smul_apply]
    field_simp [hb]
    linear_combination h₀

#print axioms peripheral_frame_unique

end
end FGLength
