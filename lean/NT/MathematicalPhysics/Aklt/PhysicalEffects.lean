import NT.MathematicalPhysics.Aklt.LocalReset

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.FiniteTensor

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem occupationEmbedding_mulVec_coeff {z : ℕ} (ψ : State V z) (hs : LocalSymmetry ψ) :
    occupationEmbedding V z *ᵥ occupationCoeff ψ=ψ := by
  classical
  funext w
  rw [Matrix.mulVec,dotProduct,sum_eq_single (upKey w)]
  · simp only [occupationEmbedding,if_true,occupationCoeff]
    rw [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (occupationScale_pos (upKey w)).ne'),
      one_mul]
    exact (constant_on_upBucket ψ hs (upKey w) w ((mem_upBucket _ _).mpr rfl)).symm
  · intro a _ ha
    simp [occupationEmbedding,Ne.symm ha]
  · simp

theorem compressOccupation_annihilates {z : ℕ} (H : Matrix (RawWord V z) (RawWord V z) ℂ)
    (ψ : State V z) (hs : LocalSymmetry ψ) (hH : H *ᵥ ψ=0) :
    compressOccupation H *ᵥ occupationCoeff ψ=0 := by
  unfold compressOccupation
  rw [←mulVec_mulVec,←mulVec_mulVec,occupationEmbedding_mulVec_coeff ψ hs,hH,mulVec_zero]

theorem compressOccupation_psd {z : ℕ} {H : Matrix (RawWord V z) (RawWord V z) ℂ}
    (hH : H.PosSemidef) : (compressOccupation H).PosSemidef :=
  hH.conjTranspose_mul_mul_same (occupationEmbedding V z)

theorem compressOccupation_one (z : ℕ) :
    compressOccupation (1 : Matrix (RawWord V z) (RawWord V z) ℂ)=1 := by
  unfold compressOccupation
  rw [Matrix.mul_one,occupationEmbedding_isometry]

theorem compressOccupation_sub {z : ℕ} (H B : Matrix (RawWord V z) (RawWord V z) ℂ) :
    compressOccupation (H-B)=compressOccupation H-compressOccupation B := by
  unfold compressOccupation
  rw [Matrix.mul_sub,Matrix.sub_mul]

end AKLT.FiniteTensor

namespace AKLT.LocalAlgebra

open FiniteTensor SpinCasimir

variable {X : Type*} [DecidableEq X]

private def pairWordEquiv (x y : X) (hxy : x≠y) (z : ℕ) :
    RawWord (↥(pairSupport x y)) z ≃ Word (PairSlots z) where
  toFun a := Sum.elim (a ⟨x,by simp [pairSupport]⟩) (a ⟨y,by simp [pairSupport]⟩)
  invFun u t := if t.val=x then u ∘ Sum.inl else u ∘ Sum.inr
  left_inv w := by
    funext t i
    have ht := t.property
    simp only [pairSupport,mem_insert,mem_singleton] at ht
    rcases ht with h|h
    · obtain rfl : t=⟨x,by simp [pairSupport]⟩ := Subtype.ext h
      simp
    · obtain rfl : t=⟨y,by simp [pairSupport]⟩ := Subtype.ext h
      simp [Ne.symm hxy]
  right_inv u := by
    funext i
    cases i <;> simp [Ne.symm hxy]

private theorem maxSpinProjector_psd {I : Type*} [Fintype I] [DecidableEq I] :
    (maxSpinProjector : Matrix (Word I) (Word I) ℂ).PosSemidef := by
  have h : (maxSpinProjector : Matrix (Word I) (Word I) ℂ)ᴴ*maxSpinProjector=maxSpinProjector := by
    rw [maxSpinProjector_hermitian,maxSpinProjector_idempotent]
  exact h ▸ posSemidef_conjTranspose_mul_self maxSpinProjector

private theorem one_sub_maxSpinProjector_psd {I : Type*} [Fintype I] [DecidableEq I] :
    (1-(maxSpinProjector : Matrix (Word I) (Word I) ℂ)).PosSemidef := by
  let P : Matrix (Word I) (Word I) ℂ := maxSpinProjector
  have ha : Pᴴ=P := maxSpinProjector_hermitian
  have hm : P*P=P := maxSpinProjector_idempotent
  have h : (1-P)ᴴ*(1-P)=1-P := by
    rw [conjTranspose_sub,conjTranspose_one,ha]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hm,sub_self,sub_zero]
  exact h ▸ posSemidef_conjTranspose_mul_self (1-P)

theorem physicalPairOn_effect (x y : X) (hxy : x≠y) (z : ℕ) :
    (physicalPairOn x y z).PosSemidef ∧ (1-physicalPairOn x y z).PosSemidef := by
  let e := pairWordEquiv x y hxy z
  have he : rawPairOn x y z = maxSpinProjector.submatrix e e := rfl
  have hP : (rawPairOn x y z).PosSemidef := he.symm ▸ (maxSpinProjector_psd (I:=PairSlots z)).submatrix e
  have hQ : (1-rawPairOn x y z).PosSemidef := by
    rw [he,←Matrix.submatrix_one_equiv e]
    exact (one_sub_maxSpinProjector_psd (I:=PairSlots z)).submatrix e
  refine ⟨compressOccupation_psd hP,?_⟩
  unfold physicalPairOn
  rw [←compressOccupation_one (V:=↥(pairSupport x y)) z,←compressOccupation_sub]
  exact compressOccupation_psd hQ

#print axioms occupationEmbedding_mulVec_coeff
#print axioms compressOccupation_annihilates
#print axioms physicalPairOn_effect

end AKLT.LocalAlgebra
