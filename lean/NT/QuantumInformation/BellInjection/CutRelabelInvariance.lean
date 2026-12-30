import NT.QuantumInformation.BellInjection.ReservoirSmallerCutBounds

open Finset Matrix
open scoped Classical BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def cutSubmatrixStarAlg (e : I ≃ J) : Matrix J J ℂ →⋆ₐ[ℝ] Matrix I I ℂ where
  __ := (Matrix.reindexAlgEquiv ℝ ℂ e.symm).toAlgHom
  map_star' _ := rfl

lemma trace_relabel_matrix (e : I ≃ J) (P : Matrix J J ℂ) :
    (P.submatrix e e).trace=P.trace :=
  e.sum_comp (fun i => P i i)

theorem vonNeumannEntropy_relabel (e : I ≃ J) {P : Matrix J J ℂ} (hP : P.IsHermitian) :
    vonNeumannEntropy (P.submatrix e e)=vonNeumannEntropy P := by
  let L := cutSubmatrixStarAlg e
  have hcont : Continuous L := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (e j)).comp (continuous_apply (e i))
  have he := L.map_cfc (R := ℝ) Real.negMulLog P Real.continuous_negMulLog.continuousOn hcont
    (show IsSelfAdjoint P from hP) (show IsSelfAdjoint (L P) from hP.submatrix e)
  change (cfc Real.negMulLog P).submatrix e e = cfc Real.negMulLog (P.submatrix e e) at he
  unfold vonNeumannEntropy
  rw [← he,trace_relabel_matrix]

theorem dualTraceNorm_relabel (e : I ≃ J) (M : Matrix J J ℂ) :
    dualTraceNorm (M.submatrix e e)=dualTraceNorm M := by
  have h := (dualTraceNorm_le_iff M (dualTraceNorm M)).mp le_rfl
  have h₁ := (dualTraceNorm_le_iff _ _).mpr (h.reindex e)
  have h' := (dualTraceNorm_le_iff (M.submatrix e e) (dualTraceNorm (M.submatrix e e))).mp le_rfl
  have h₂ := (dualTraceNorm_le_iff _ _).mpr (h'.reindex e.symm)
  rw [show (M.submatrix e e).submatrix e.symm e.symm=M by ext i j; simp] at h₂
  exact le_antisymm h₁ h₂

variable {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']

lemma traceOutRight_relabel_prod (e : A ≃ A') (f : B ≃ B')
    (P : Matrix (A'×B') (A'×B') ℂ) :
    traceOutRight (P.submatrix (e.prodCongr f) (e.prodCongr f))=
      (traceOutRight P).submatrix e e := by
  ext a a'
  exact f.sum_comp (fun b => P (e a,b) (e a',b))

lemma traceOutLeft_relabel_prod (e : A ≃ A') (f : B ≃ B')
    (P : Matrix (A'×B') (A'×B') ℂ) :
    traceOutLeft (P.submatrix (e.prodCongr f) (e.prodCongr f))=
      (traceOutLeft P).submatrix f f := by
  ext b b'
  exact e.sum_comp (fun a => P (a,f b) (a,f b'))

lemma traceOutLeft_traceOutRight_assoc (P : Matrix ((A×B)×A') ((A×B)×A') ℂ) :
    traceOutLeft (traceOutRight P) =
      traceOutRight (traceOutLeft (P.submatrix (Equiv.prodAssoc A B A').symm
        (Equiv.prodAssoc A B A').symm)) := by
  ext b b'
  change (∑ a : A,∑ c : A',P ((a,b),c) ((a,b'),c)) =
    ∑ c : A',∑ a : A,P ((a,b),c) ((a,b'),c)
  exact Finset.sum_comm

variable [DecidableEq A] [DecidableEq B] [DecidableEq B']

lemma withUniform_relabel_right (f : B ≃ B') (σ : Matrix A A ℂ) :
    (withUniform B' σ).submatrix ((Equiv.refl A).prodCongr f) ((Equiv.refl A).prodCongr f)=
      withUniform B σ := by
  ext x y
  simp only [Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,withUniform_apply,
    Equiv.apply_eq_iff_eq,Fintype.card_congr f]

variable [DecidableEq A']

lemma withUniform_relabel_prod_assoc (σ : Matrix A A ℂ) :
    (withUniform (B×A') σ).submatrix (Equiv.prodAssoc A B A') (Equiv.prodAssoc A B A') =
      withUniform A' (withUniform B σ) := by
  ext ⟨⟨r,i⟩,j⟩ ⟨⟨s,k⟩,l⟩
  simp only [Matrix.submatrix_apply,Equiv.prodAssoc_apply,withUniform_apply,Prod.mk.injEq,
    Fintype.card_prod,Nat.cast_mul]
  by_cases hi : i=k <;> by_cases hj : j=l <;> simp [hi,hj,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

#print axioms vonNeumannEntropy_relabel
#print axioms dualTraceNorm_relabel
#print axioms traceOutRight_relabel_prod
#print axioms traceOutLeft_traceOutRight_assoc

end
end FastScramblers
