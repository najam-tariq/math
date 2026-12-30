import NT.DiscreteGeometry.MixedPackings.PeriodicSphereIsolation

open Set Matrix Finset
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators
namespace TSStack
noncomputable section

def gramChange (F : Mat4) : Mat4 := Fᵀ*F-1

def quadratic4 (C : Mat4) (v : Fin 4→ℝ) : ℝ := v ⬝ᵥ C *ᵥ v

def rootSign (b : Bool) : ℝ := if b then 1 else -1

def rootVector4 (i j : Fin 4) (b : Bool) : Fin 4→ℝ :=
  Pi.single i 1 + Pi.single j (rootSign b)

def fromPointVector (v : Fin 4→ℝ) : Point :=
  (fun i => v i.castSucc,v (Fin.last 3))

@[simp] theorem pointVector_fromPointVector (v : Fin 4→ℝ) :
    pointVector (fromPointVector v)=v := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact Fin.snoc_last _ _
  · exact Fin.snoc_castSucc _ _ _

@[simp] theorem fromPointVector_pointVector (p : Point) : fromPointVector (pointVector p)=p :=
  pointVector_injective (pointVector_fromPointVector _)

theorem dot4_eq_dotProduct (p q : Point) : dot4 p q=pointVector p ⬝ᵥ pointVector q := by
  simp only [dot4,dot3,pointVector,dotProduct,Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem dot_linear4_eq_quadratic4 (C : Mat4) (p : Point) :
    dot4 p (linear4 C p)=quadratic4 C (pointVector p) := by
  rw [dot4_eq_dotProduct,pointVector_linear4,quadratic4]

theorem gramChange_symmetric (F : Mat4) : (gramChange F)ᵀ=gramChange F := by
  rw [gramChange,transpose_sub,transpose_mul,transpose_transpose,transpose_one]

theorem quadratic4_gramChange (F : Mat4) (p : Point) :
    quadratic4 (gramChange F) (pointVector p)=distSq 0 (linear4 F p)-distSq 0 p := by
  rw [quadratic4,gramChange,sub_mulVec,dotProduct_sub,one_mulVec,
    distSq_zero_pointVector,distSq_zero_pointVector,pointVector_linear4,
    ← mulVec_mulVec, mulVec_transpose,
    dotProduct_comm (pointVector p) ((F *ᵥ pointVector p) ᵥ* F), ← dotProduct_mulVec]

theorem quadratic4_rootVector (C : Mat4) (i j : Fin 4) (b : Bool) :
    quadratic4 C (rootVector4 i j b)=
      C i i+rootSign b*(C i j+C j i)+(rootSign b)^2*C j j := by
  simp only [quadratic4,rootVector4,Matrix.mulVec_add,Matrix.mulVec_single,
    dotProduct_add,add_dotProduct,single_dotProduct,Pi.smul_apply,op_smul_eq_mul,Matrix.col_apply]
  ring

theorem RootCone_iff_rootQuadratics {C : Mat4} (hs : Cᵀ=C) :
    RootCone C ↔ ∀ i j : Fin 4, i≠j → ∀ b : Bool, 0≤quadratic4 C (rootVector4 i j b) := by
  have hsym (i j : Fin 4) : C j i=C i j := congrFun (congrFun hs i) j
  constructor
  · intro h i j hij b
    obtain ⟨hp,hm⟩ := h i j hij
    rw [quadratic4_rootVector,hsym i j]
    cases b
    · simp only [rootSign,Bool.false_eq_true,if_false]
      linarith only [hm]
    · simp only [rootSign,if_true]
      linarith only [hp]
  · intro h i j hij
    have hp := h i j hij true
    have hm := h i j hij false
    rw [quadratic4_rootVector,hsym i j] at hp hm
    constructor
    · simp only [rootSign,if_true] at hp
      linarith only [hp]
    · simp only [rootSign,Bool.false_eq_true,if_false] at hm
      linarith only [hm]

theorem distSq_rootVector (i j : Fin 4) (h : i≠j) (b : Bool) :
    distSq 0 (fromPointVector (rootVector4 i j b))=2 := by
  rw [distSq_zero_pointVector,pointVector_fromPointVector]
  have he := quadratic4_rootVector (1:Mat4) i j b
  unfold quadratic4 at he
  rw [one_mulVec,one_apply_ne h,one_apply_ne h.symm,one_apply_eq,one_apply_eq] at he
  rw [he]
  cases b <;> norm_num [rootSign]

lemma trace4_eq_trace (C : Mat4) : trace4 C=Matrix.trace C := by
  simp [trace4,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_four]

/-- No small symmetric nonzero Gram change passes all signed root
tests and the actual determinant bound. The same nonlinear local
isolation theorem used for the periodic cell applies to these tests. -/
theorem symmetric_rootCone_local_det_isolation :
    ∃ δ>0, ∀ C : Mat4, Cᵀ=C → ‖C‖<δ → (1+C).det≤1 → RootCone C → C=0 := by
  let S : Set Mat4 := {C | Cᵀ=C}
  let I := {ij : Fin 4×Fin 4 // ij.1≠ij.2} × Bool
  let base (e : I) := fromPointVector (rootVector4 e.1.val.1 e.1.val.2 e.2)
  let changeAt (e : I) (C : Mat4) := linear4 C (base e)
  have hs : IsClosed S := isClosed_eq continuous_id.matrix_transpose continuous_id
  have hsmul (t : ℝ) (C : Mat4) (hc : C∈S) : t • C∈S := by
    change (t • C)ᵀ=t • C
    rw [Matrix.transpose_smul,hc]
  have hker (C : Mat4) (hc : C∈S) (htr : Matrix.trace C≤0)
      (hQ : ∀ e : I, 0≤dot4 (base e) (changeAt e C)) : C=0 := by
    have hsym : Cᵀ=C := hc
    have hroot : RootCone C := (RootCone_iff_rootQuadratics hsym).mpr (by
      intro i j hij b
      have h := hQ (⟨(i,j),hij⟩,b)
      change 0≤dot4 (fromPointVector (rootVector4 i j b))
        (linear4 C (fromPointVector (rootVector4 i j b))) at h
      rwa [dot_linear4_eq_quadratic4,pointVector_fromPointVector] at h)
    exact (rootCone_trace_eq_zero hroot).mp
      (le_antisymm (by simpa [trace4_eq_trace] using htr) (rootCone_trace_bounds hroot).1)
  obtain ⟨δ,hδ,hiso⟩ := local_isolation_of_strain_kernel S hs hsmul id continuous_id
    (fun _ _ => rfl) base changeAt
    (fun e => action_matrix_continuous (base e))
    (fun e t C => action_smul_matrix C (base e) t) hker
  refine ⟨δ,hδ,?_⟩
  intro C hsym hC hDet hRoot
  apply hiso C hsym hC hDet
  intro e
  have hb : 0≤dot4 (base e) (changeAt e C) := by
    rw [show changeAt e C=linear4 C (base e) from rfl,dot_linear4_eq_quadratic4]
    change 0≤quadratic4 C (pointVector (fromPointVector (rootVector4 e.1.val.1 e.1.val.2 e.2)))
    rw [pointVector_fromPointVector]
    exact (RootCone_iff_rootQuadratics hsym).mp hRoot _ _ e.1.property _
  have he := distSq_expand (0:Point) (base e) 0 (changeAt e C) (1:ℝ)
  simp only [one_smul,add_zero,sub_zero,mul_one,one_pow,one_mul] at he
  rw [he]
  have hnonneg : 0≤distSq 0 (changeAt e C) :=
    add_nonneg (sqr_nonneg _) (sq_nonneg _)
  linarith only [hb,hnonneg]

#print axioms RootCone_iff_rootQuadratics
#print axioms symmetric_rootCone_local_det_isolation

end
end TSStack
