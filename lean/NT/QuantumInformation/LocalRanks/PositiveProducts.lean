import NT.QuantumInformation.LocalRanks.HaarDiagonalMean
import NT.QuantumInformation.LocalRanks.ProductTests
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Finset Matrix
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {I A D K : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype K]

def pureOf (a : I→ℂ) : Matrix I I ℂ := vecMulVec a (star a)

theorem pureOf_trace {a : I→ℂ} (h : squaredSize a=1) : (pureOf a).trace=1 := by
  rw [pureOf,Matrix.trace_vecMulVec]
  unfold dotProduct
  simp only [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum]
  change (↑(squaredSize a):ℂ)=1
  rw [h,Complex.ofReal_one]

theorem tensorPure_tensor (a : A→ℂ) (b : D→ℂ) :
    pureOf a ⊗ₖ pureOf b = pureOf (tensorVector a b) := by
  ext i j
  simp only [pureOf,tensorVector,Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply,StarMul.star_mul]
  ring

theorem tensor_squares_prod (a : A→ℂ) (b : D→ℂ) :
    squaredSize (tensorVector a b)=squaredSize a*squaredSize b := by
  unfold squaredSize
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [tensorVector,norm_mul,mul_pow,Finset.mul_sum]

def eigVec {P : Matrix I I ℂ} (hP : P.IsHermitian) (i : I) : I→ℂ :=
  (hP.eigenvectorUnitary : Matrix I I ℂ).col i

theorem eigVec_normalized {P : Matrix I I ℂ} (hP : P.IsHermitian) (i : I) :
    squaredSize (eigVec hP i)=1 := by
  rw [eigVec,Matrix.IsHermitian.eigenvectorUnitary_col_eq]
  have he := EuclideanSpace.norm_sq_eq (hP.eigenvectorBasis i)
  rw [hP.eigenvectorBasis.norm_eq_one,one_pow] at he
  exact he.symm

theorem spectral_rankOne_expansion {P : Matrix I I ℂ} (hP : P.IsHermitian) :
    P=∑ i,hP.eigenvalues i • pureOf (eigVec hP i) := by
  have h := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at h
  exact h.trans (diagonal_sandwich_expand _ _)

theorem psd_tensor_rankOne_expansion (P : Matrix A A ℂ) (Q : Matrix D D ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    P ⊗ₖ Q = ∑ ij : A×D,(hP.isHermitian.eigenvalues ij.1*hQ.isHermitian.eigenvalues ij.2) •
      pureOf (tensorVector (eigVec hP.isHermitian ij.1) (eigVec hQ.isHermitian ij.2)) := by
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    rw [spectral_rankOne_expansion hP.isHermitian,spectral_rankOne_expansion hQ.isHermitian]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
    Finset.sum_mul,Finset.mul_sum,← tensorPure_tensor,RCLike.real_smul_eq_coe_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [RCLike.ofReal_mul]
  ring

/-- A trace-one finite sum of positive product matrices belongs to
the actual convex hull of normalized pure products. No normalization
of a zero positive factor, or choice of its support, is needed. -/
theorem separable_of_psd_products (F : K→Matrix A A ℂ) (G : K→Matrix D D ℂ)
    (hF : ∀ k,(F k).PosSemidef) (hG : ∀ k,(G k).PosSemidef)
    (ht : (∑ k,F k ⊗ₖ G k).trace=1) :
    (∑ k,F k ⊗ₖ G k)∈separableDensities := by
  let w (p : K×(A×D)) :=
    (hF p.1).isHermitian.eigenvalues p.2.1 * (hG p.1).isHermitian.eigenvalues p.2.2
  let f (p : K×(A×D)) := eigVec (hF p.1).isHermitian p.2.1
  let g (p : K×(A×D)) := eigVec (hG p.1).isHermitian p.2.2
  let M (p : K×(A×D)) := pureOf (tensorVector (f p) (g p))
  have he : (∑ k,F k ⊗ₖ G k)=∑ p,w p • M p := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => psd_tensor_rankOne_expansion _ _ (hF k) (hG k)
  have hf (p : K×(A×D)) : squaredSize (f p)=1 := eigVec_normalized _ _
  have hg (p : K×(A×D)) : squaredSize (g p)=1 := eigVec_normalized _ _
  have htM (p : K×(A×D)) : (M p).trace=1 :=
    pureOf_trace (by rw [tensor_squares_prod,hf,hg,one_mul])
  have hws : ∑ p,w p=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    calc
      _ = ∑ p,(w p • M p).trace := by
        apply Finset.sum_congr rfl
        intro p _
        have hs : w p • M p=((w p:ℝ):ℂ) • M p := by
          ext i j
          change (w p) • (M p i j) = (w p:ℂ) * M p i j
          exact RCLike.real_smul_eq_coe_mul (K:=ℂ) _ _
        have ht₁ : ((w p:ℂ) • M p).trace=(w p:ℂ) := by
          calc
            _ = (w p:ℂ) • (M p).trace := Matrix.trace_smul _ _
            _ = _ := by rw [htM,smul_eq_mul,mul_one]
        exact ht₁.symm.trans (congrArg Matrix.trace hs.symm)
      _ = _ := by rw [← Matrix.trace_sum,← he,ht]
  rw [he]
  apply (convex_convexHull ℝ productPureDensities).sum_mem (w:=w) (z:=M) (t:=Finset.univ) ?_ hws
  · intro k _
    exact subset_convexHull ℝ _ ⟨f k,g k,hf k,hg k,rfl⟩
  · intro k _
    exact mul_nonneg ((hF k.1).eigenvalues_nonneg _) ((hG k.1).eigenvalues_nonneg _)

#print axioms spectral_rankOne_expansion
#print axioms separable_of_psd_products

end
end SeparableVolume
