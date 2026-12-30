import NT.QuantumInformation.LocalRanks.SpecialUnitaryCurvature
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset Matrix Real
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ
local notation "S" => specialUnitaryAlgebra J

omit [DecidableEq J] in
private theorem pair_symm (X Y : S) : specialUnitaryPair Y X = specialUnitaryPair X Y := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose ((Y : M)ᴴ * (X : M)))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_re] at h
  exact h.symm

omit [DecidableEq J] in
private theorem pair_add_left (X Y Z : S) :
    specialUnitaryPair (X + Y) Z = specialUnitaryPair X Z + specialUnitaryPair Y Z := by
  simp only [specialUnitaryPair, Submodule.coe_add, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.trace_add, Complex.add_re]

omit [DecidableEq J] in
private theorem pair_smul_left (X Y : S) (r : ℝ) :
    specialUnitaryPair (r • X) Y = r * specialUnitaryPair X Y := by
  have hstar : star r = r := star_trivial _
  simp only [specialUnitaryPair, Submodule.coe_smul, Matrix.conjTranspose_smul, hstar,
    Matrix.smul_mul, Matrix.trace_smul]
  change ((r : ℂ) * (((X : M)ᴴ * (Y : M)).trace)).re = _
  simp [Complex.mul_re]

private theorem pair_definite (X : S) (h : specialUnitaryPair X X = 0) : X = 0 := by
  rw [specialUnitaryPair_self, hs_sq] at h
  apply Subtype.ext
  ext i j
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    Finset.sum_nonneg (fun l _ => sq_nonneg ‖(X : M) k l‖))).mp h i (mem_univ i)
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
    sq_nonneg ‖(X : M) i l‖)).mp hrow j (mem_univ j)
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hentry)

/-- The real trace pairing, made into an inner product without choosing
any normalization on the ambient matrix algebra. -/
@[implicit_reducible] private def suInnerCore : InnerProductSpace.Core ℝ S where
  inner := specialUnitaryPair
  conj_inner_symm := by intro x y; exact pair_symm x y
  re_inner_nonneg := by intro x; exact (specialUnitaryPair_self x).symm ▸ sq_nonneg _
  add_left := pair_add_left
  smul_left := pair_smul_left
  definite := pair_definite

/-- An orthonormal basis for the actual real tangent algebra in the exact
Hilbert–Schmidt metric. No ambient operator-norm orthogonality is assumed. -/
theorem specialUnitary_orthonormal_frame :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S, ∀ i j,
      specialUnitaryPair (b i) (b j) = if i = j then 1 else 0 := by
  let c := suInnerCore (J := J)
  letI : NormedAddCommGroup S := c.toNormedAddCommGroup
  letI : InnerProductSpace.Core ℝ S := c
  letI : InnerProductSpace ℝ S := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ S)
  let b := stdOrthonormalBasis ℝ S
  refine ⟨b.toBasis, ?_⟩
  exact orthonormal_iff_ite.mp b.orthonormal

/-- Taking the real Hilbert–Schmidt pairing against one fixed direction. -/
def suPairLinear (Y : S) : S →ₗ[ℝ] ℝ where
  toFun X := specialUnitaryPair X Y
  map_add' X Z := pair_add_left X Z Y
  map_smul' r X := pair_smul_left X Y r

variable {ι : Type*} [Fintype ι]

/-- The tested orientation of the pairing is explicit in the basis coordinates. -/
def SUFrameIsOrthonormal (b : Module.Basis ι ℝ S) : Prop := by
  classical
  exact ∀ i j, specialUnitaryPair (b i) (b j) = if i = j then 1 else 0

omit [DecidableEq J] in
theorem suPair_basis_coord (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    (X : S) (j : ι) : specialUnitaryPair X (b j) = b.repr X j := by
  classical
  have h := congrArg (suPairLinear (b j)) (b.sum_repr X)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ i, b.repr X i * specialUnitaryPair (b i) (b j)) = specialUnitaryPair X (b j) at h
  rw [← h]
  simp [show ∀ i, specialUnitaryPair (b i) (b j) = if i = j then 1 else 0 from fun i => hb i j, mul_ite]

omit [DecidableEq J] in
theorem suPair_sum_repr (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b) (X Y : S) :
    specialUnitaryPair X Y = ∑ i, b.repr X i * b.repr Y i := by
  have h := congrArg (suPairLinear Y) (b.sum_repr X)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ i, b.repr X i * specialUnitaryPair (b i) Y) = specialUnitaryPair X Y at h
  rw [← h]
  exact sum_congr rfl fun i _ => by
    rw [pair_symm Y (b i), suPair_basis_coord b hb]

/-- The matrix of any adjoint action is skew in the actual metric frame. -/
theorem suFrame_ad_skew (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b) (X : S)
    (i j : ι) : b.repr (specialUnitaryAd X (b i)) j + b.repr (specialUnitaryAd X (b j)) i = 0 := by
  rw [← suPair_basis_coord b hb, ← suPair_basis_coord b hb]
  simpa only [pair_symm (specialUnitaryAd X (b j)) (b i)] using specialUnitary_ad_pair X (b i) (b j)

private theorem suFrame_neg_trace_eq (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b) (X : S) :
    -(LinearMap.trace ℝ S (specialUnitaryAd X ∘ₗ specialUnitaryAd X)) =
      ∑ i, specialUnitaryPair (specialUnitaryAd X (b i)) (specialUnitaryAd X (b i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, ← suPair_basis_coord b hb]
  linarith only [specialUnitary_ad_pair X (specialUnitaryAd X (b i)) (b i)]

/-- One quarter the sum of squared bracket evaluations is the real Ricci
coefficient times the squared length of the gradient coordinates. -/
theorem suFrame_bracket_square_sum (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    (q : S →ₗ[ℝ] ℝ) :
    (∑ i, ∑ j, q (specialUnitaryAd (b i) (b j)) ^ 2) / 4 =
      ((Fintype.card J : ℝ) / 2) * ∑ i, (q (b i)) ^ 2 := by
  let X := b.equivFun.symm (fun i => q (b i))
  have hx (i : ι) : b.repr X i = q (b i) := by
    rw [← Module.Basis.equivFun_apply, show X = b.equivFun.symm (fun j => q (b j)) from rfl,
      LinearEquiv.apply_symm_apply]
  have hq (Y : S) : q Y = specialUnitaryPair Y X := by
    rw [suPair_sum_repr b hb]
    have h := congrArg q (b.sum_repr Y)
    simpa only [map_sum, map_smul, smul_eq_mul, hx] using h.symm
  have hij (i j : ι) : q (specialUnitaryAd (b i) (b j)) =
      b.repr (specialUnitaryAd X (b i)) j := by
    rw [hq, ← suPair_basis_coord b hb]
    have h := specialUnitary_ad_pair (b i) (b j) X
    rw [specialUnitaryAd_antisym (b i) X] at h
    have hn : specialUnitaryPair (b j) (-specialUnitaryAd X (b i)) =
        -specialUnitaryPair (specialUnitaryAd X (b i)) (b j) := by
      rw [pair_symm _ (b j)]
      exact (suPairLinear (b j)).map_neg _
    linarith only [h,hn]
  have he (i : ι) : (∑ j, q (specialUnitaryAd (b i) (b j)) ^ 2) =
      specialUnitaryPair (specialUnitaryAd X (b i)) (specialUnitaryAd X (b i)) := by
    rw [suPair_sum_repr b hb]
    simp only [hij, pow_two]
  simp_rw [he]
  rw [← suFrame_neg_trace_eq b hb]
  have htrace := specialUnitary_frame_ricci X
  rw [map_smul, smul_eq_mul] at htrace
  have hnorm : specialUnitaryPair X X = ∑ i, (q (b i))^2 := by
    rw [suPair_sum_repr b hb]
    simp only [hx, pow_two]
  rw [← hnorm]
  linarith only [htrace]

#print axioms specialUnitary_orthonormal_frame
#print axioms suFrame_ad_skew
#print axioms suFrame_bracket_square_sum

end
end SeparableVolume
