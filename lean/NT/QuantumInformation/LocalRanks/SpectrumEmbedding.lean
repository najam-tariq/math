import NT.QuantumInformation.LocalRanks.SpectrumTail
import NT.QuantumInformation.LocalRanks.HaarDiagonalMean

open Finset Matrix
open scoped Matrix BigOperators
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateEmbedding (S : Finset I) : Matrix I ↥S ℂ :=
  (1:Matrix I I ℂ).submatrix id Subtype.val

def outsideDiagonal (S : Finset I) (a : I→ℝ) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if i∈S then 0 else (a i:ℂ)

lemma coordinateEmbedding_apply (S : Finset I) (i : I) (j : ↥S) :
    coordinateEmbedding S i j=if i=j.val then 1 else 0 := by
  rfl

theorem coordinateEmbedding_gram (S : Finset I) :
    (coordinateEmbedding S)ᴴ*coordinateEmbedding S=1 := by
  unfold coordinateEmbedding
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  change (1:Matrix I I ℂ).submatrix Subtype.val (Equiv.refl I) *
    (1:Matrix I I ℂ).submatrix (Equiv.refl I) Subtype.val=1
  rw [Matrix.submatrix_mul_equiv,Matrix.one_mul]
  exact Matrix.submatrix_one_embedding (Function.Embedding.subtype (·∈S))

theorem outsideDiagonal_hermitian (S : Finset I) (a : I→ℝ) :
    (outsideDiagonal S a)ᴴ=outsideDiagonal S a := by
  ext i j
  by_cases h : i=j
  · subst j
    by_cases hi : i∈S <;>
      simp [outsideDiagonal,Matrix.conjTranspose_apply,hi]
  · simp [outsideDiagonal,Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne,h,Ne.symm h]

theorem outsideDiagonal_mul_embedding (S : Finset I) (a : I→ℝ) :
    outsideDiagonal S a*coordinateEmbedding S=0 := by
  ext i j
  rw [outsideDiagonal,Matrix.diagonal_mul,coordinateEmbedding_apply,Matrix.zero_apply]
  by_cases h : i=j.val
  · simp [h,j.property]
  · simp [h]

theorem diagonal_partition (S : Finset I) (a : I→ℝ) :
    Matrix.diagonal (fun i => (a i:ℂ)) =
      outsideDiagonal S a+tailSpectrum (coordinateEmbedding S) (fun i : ↥S => a i.val) := by
  unfold tailSpectrum
  rw [diagonal_sandwich_expand]
  ext i j
  by_cases hi : i∈S
  · rw [Matrix.add_apply,outsideDiagonal]
    have hd : ((Matrix.diagonal fun i => if i∈S then 0 else (a i:ℂ)) : Matrix I I ℂ) i j=0 := by
      by_cases h : i=j
      · subst j; simp [hi]
      · simp [Matrix.diagonal_apply,h]
    rw [hd,zero_add,Matrix.sum_apply,Finset.sum_eq_single (⟨i,hi⟩ : ↥S)]
    · by_cases h : j=i
      · subst j
        simp [Matrix.smul_apply,rankEffect,coordinateEmbedding_apply,Matrix.vecMulVec_apply,
          Matrix.col_apply,RCLike.real_smul_eq_coe_mul]
      · simp [Matrix.smul_apply,rankEffect,coordinateEmbedding_apply,Matrix.vecMulVec_apply,
          Matrix.col_apply,h,Ne.symm h]
    · intro k _ hk
      have hn : ¬ i=k.val := fun hh => hk (Subtype.ext hh.symm)
      simp [Matrix.smul_apply,rankEffect,coordinateEmbedding_apply,Matrix.col_apply,hn,Matrix.vecMulVec_apply]
    · simp
  · rw [Matrix.add_apply,Matrix.sum_apply,Finset.sum_eq_zero]
    · by_cases h : i=j
      · subst j; simp [outsideDiagonal,hi]
      · simp [outsideDiagonal,Matrix.diagonal_apply,h]
    · intro k _
      have hn : ¬ i=k.val := fun hh => hi (hh.symm ▸ k.property)
      simp [Matrix.smul_apply,rankEffect,coordinateEmbedding_apply,Matrix.col_apply,hn,Matrix.vecMulVec_apply]

theorem mean_tail_restrict (a : I→ℝ) :
    mean (fun i : ↥(tailSet a) => a i.val)=tailMean a := by
  unfold mean tailMean
  rw [Fintype.card_coe,Finset.sum_coe_sort]

theorem tail_deviation_restrict (a : I→ℝ) :
    (∑ i : ↥(tailSet a),|a i.val-mean (fun j : ↥(tailSet a) => a j.val)|)=tailDeviation a := by
  rw [mean_tail_restrict]
  exact Finset.sum_coe_sort (tailSet a) (fun i => |a i-tailMean a|)

#print axioms diagonal_partition
#print axioms tail_deviation_restrict
end
end SeparableVolume
