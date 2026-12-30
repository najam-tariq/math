import NT.QuantumInformation.LocalRanks.MatrixKillingTrace
import Mathlib.Algebra.Star.Module
import Mathlib.RingTheory.AlgebraTower

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace SeparableVolume
noncomputable section

/-- Restricting a complex endomorphism to real scalars doubles the real part
of its complex trace. The two diagonal entries on `1, I` give the same real part. -/
private theorem real_trace_restrict_complex {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (F : V →ₗ[ℂ] V) (G : V →ₗ[ℝ] V) (hFG : ∀ A, G A = F A) :
    LinearMap.trace ℝ V G =
      2 * (LinearMap.trace ℂ V F).re := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b),
    LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.smulTower_repr,
    Module.Basis.smulTower_apply, hFG, map_smul,
    Finsupp.smul_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.re_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  ring

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

private def realify (F : M →ₗ[ℂ] M) : M →ₗ[ℝ] M where
  toFun := F
  map_add' := F.map_add
  map_smul' c A := by
    change F ((c : ℂ) • A) = (c : ℂ) • F A
    exact map_smul F (c : ℂ) A

private instance finiteHermitian : Module.Finite ℝ (selfAdjoint M) := by
  change Module.Finite ℝ (selfAdjoint.submodule ℝ M)
  infer_instance

private instance finiteSkewHermitian : Module.Finite ℝ (skewAdjoint M) := by
  change Module.Finite ℝ (skewAdjoint.submodule ℝ M)
  infer_instance

/-- The real special-unitary algebra: skew-Hermitian matrices of complex trace zero. -/
def specialUnitaryAlgebra (J : Type*) [Fintype J] : Submodule ℝ (Matrix J J ℂ) :=
  skewAdjoint.submodule ℝ (Matrix J J ℂ) ⊓ (Matrix.traceLinearMap J ℝ ℂ).ker

omit [DecidableEq J] in
@[simp] theorem mem_specialUnitaryAlgebra (X : M) :
    X ∈ specialUnitaryAlgebra J ↔ Xᴴ = -X ∧ X.trace = 0 := by
  change (star X = -X ∧ X.trace = 0) ↔ _
  rw [Matrix.star_eq_conjTranspose]

private theorem ad_apply (X A : M) : matrixAd X A = X * A - A * X := rfl

private theorem ad_star (X A : M) (hX : star X = -X) :
    star (matrixAd X A) = matrixAd X (star A) := by
  simp only [ad_apply, star_sub, Matrix.star_mul, hX, mul_neg, neg_mul]
  abel

private theorem ad_trace_zero (X A : M) : (matrixAd X A).trace = 0 := by
  rw [ad_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def adSkew (X : skewAdjoint M) : skewAdjoint M →ₗ[ℝ] skewAdjoint M :=
  (realify (matrixAd (X : M))).restrict (p := skewAdjoint.submodule ℝ M)
    (q := skewAdjoint.submodule ℝ M) (fun A hA => by
      change star (matrixAd (X : M) A) = -matrixAd (X : M) A
      rw [ad_star _ _ X.2, skewAdjoint.mem_iff.mp hA, map_neg])

private def adHerm (X : skewAdjoint M) : selfAdjoint M →ₗ[ℝ] selfAdjoint M :=
  (realify (matrixAd (X : M))).restrict (p := selfAdjoint.submodule ℝ M)
    (q := selfAdjoint.submodule ℝ M) (fun A hA => by
      change star (matrixAd (X : M) A) = matrixAd (X : M) A
      rw [ad_star _ _ X.2, hA.star_eq])

private def skewToHerm : skewAdjoint M ≃ₗ[ℝ] selfAdjoint M :=
  LinearEquiv.ofBijective skewAdjoint.negISMul ⟨fun a b h => Subtype.ext (by
    rw [← skewAdjoint.I_smul_neg_I a, ← skewAdjoint.I_smul_neg_I b, h]), fun a => by
    let v : skewAdjoint M := ⟨I • (a : M), by
      rw [skewAdjoint.mem_iff, star_smul, Complex.star_def, Complex.conj_I, a.2.star_eq, neg_smul]⟩
    refine ⟨v, Subtype.ext ?_⟩
    change -I • (I • (a : M)) = (a : M)
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]⟩

private theorem skewToHerm_ad (X A : skewAdjoint M) :
    skewToHerm (adSkew X A) = adHerm X (skewToHerm A) := by
  apply Subtype.ext
  change -I • (matrixAd (X : M) (A : M)) = matrixAd (X : M) (-I • (A : M))
  rw [map_smul]

private theorem product_ad (X : skewAdjoint M) :
    (StarModule.decomposeProdAdjoint ℝ M).symm.conj ((adHerm X).prodMap (adSkew X)) =
      realify (matrixAd (X : M)) := by
  let e := StarModule.decomposeProdAdjoint ℝ M
  ext A : 1
  obtain ⟨p, rfl⟩ := e.symm.surjective A
  rcases p with ⟨h,s⟩
  rw [LinearEquiv.conj_apply_apply]
  change e.symm (((adHerm X).prodMap (adSkew X)) (e (e.symm (h,s)))) =
    matrixAd (X : M) (e.symm (h,s))
  rw [e.apply_symm_apply, LinearMap.prodMap_apply]
  simp only [e, StarModule.decomposeProdAdjoint_symm_apply, map_add]
  rfl

private theorem skew_ad_trace_pair (X Y : skewAdjoint M) :
    LinearMap.trace ℝ _ (adSkew X ∘ₗ adSkew Y) =
      (LinearMap.trace ℂ _ (matrixAd (X : M) ∘ₗ matrixAd (Y : M))).re := by
  let e := StarModule.decomposeProdAdjoint ℝ M
  have he : e.symm.conj ((adHerm X ∘ₗ adHerm Y).prodMap (adSkew X ∘ₗ adSkew Y)) =
      realify (matrixAd (X : M) ∘ₗ matrixAd (Y : M)) := by
    have hprod : (adHerm X ∘ₗ adHerm Y).prodMap (adSkew X ∘ₗ adSkew Y) =
        ((adHerm X).prodMap (adSkew X)) ∘ₗ ((adHerm Y).prodMap (adSkew Y)) := rfl
    rw [hprod]
    ext A : 1
    change (e.symm.conj (((adHerm X).prodMap (adSkew X)) ∘ₗ
      ((adHerm Y).prodMap (adSkew Y)))) A = _
    rw [show e.symm.conj (((adHerm X).prodMap (adSkew X)) ∘ₗ ((adHerm Y).prodMap (adSkew Y))) =
      (e.symm.conj ((adHerm X).prodMap (adSkew X))) ∘ₗ
      (e.symm.conj ((adHerm Y).prodMap (adSkew Y))) from by
        ext B : 1; simp [LinearEquiv.conj_apply_apply, LinearMap.comp_apply]]
    rw [product_ad X, product_ad Y]
    rfl
  have hh : skewToHerm.conj (adSkew X ∘ₗ adSkew Y) = adHerm X ∘ₗ adHerm Y := by
    ext H : 1
    simp only [LinearEquiv.conj_apply_apply, LinearMap.comp_apply, skewToHerm_ad,
      LinearEquiv.apply_symm_apply]
  have ht := congrArg (LinearMap.trace ℝ M) he
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap'] at ht
  letI : IsScalarTower ℝ ℂ M := ⟨fun r z A => by
    change ((r : ℂ) * z) • A = (r : ℂ) • (z • A)
    exact SemigroupAction.mul_smul _ _ _⟩
  have hr := @real_trace_restrict_complex M _ _ _ ‹IsScalarTower ℝ ℂ M› _
    (matrixAd (X : M) ∘ₗ matrixAd (Y : M))
    (realify (matrixAd (X : M) ∘ₗ matrixAd (Y : M))) (fun _ => rfl)
  rw [hr] at ht
  have hg := LinearMap.trace_conj' (adSkew X ∘ₗ adSkew Y) skewToHerm
  rw [hh] at hg
  linarith only [ht,hg]

private def specialAsSkew : specialUnitaryAlgebra J →ₗ[ℝ] skewAdjoint M :=
  (Submodule.inclusion (show specialUnitaryAlgebra J ≤ skewAdjoint.submodule ℝ M from inf_le_left))

private def adToSpecial (X : skewAdjoint M) : skewAdjoint M →ₗ[ℝ] specialUnitaryAlgebra J :=
  ((skewAdjoint.submodule ℝ M).subtype.comp (adSkew X)).codRestrict _ (fun A =>
    ⟨(adSkew X A).2, ad_trace_zero (X : M) (A : M)⟩)

/-- The literal real commutator operator on the traceless skew-Hermitian subspace. -/
def specialUnitaryAd (X : specialUnitaryAlgebra J) :
    specialUnitaryAlgebra J →ₗ[ℝ] specialUnitaryAlgebra J :=
  (adToSpecial (specialAsSkew X)).comp specialAsSkew

@[simp] theorem specialUnitaryAd_apply (X A : specialUnitaryAlgebra J) :
    (specialUnitaryAd X A : M) = (X : M) * (A : M) - (A : M) * (X : M) := rfl

/-- The real Killing trace is exactly the real part of the ambient complex trace.
The scalar directions do not contribute: each commutator already lands in trace zero. -/
theorem specialUnitary_killing_trace (X Y : specialUnitaryAlgebra J) :
    LinearMap.trace ℝ _ (specialUnitaryAd X ∘ₗ specialUnitaryAd Y) =
      (LinearMap.trace ℂ _ (matrixAd (X : M) ∘ₗ matrixAd (Y : M))).re := by
  let f := (adToSpecial (specialAsSkew X)).comp (adSkew (specialAsSkew Y))
  let g := specialAsSkew (J := J)
  have h := LinearMap.trace_comp_comm' g f
  change LinearMap.trace ℝ _ (specialUnitaryAd X ∘ₗ specialUnitaryAd Y) =
    LinearMap.trace ℝ _ (adSkew (specialAsSkew X) ∘ₗ adSkew (specialAsSkew Y)) at h
  rw [h, skew_ad_trace_pair]
  rfl

/-- The negative one-quarter Killing form, evaluated on the actual real
special-unitary algebra with the ambient Hilbert–Schmidt normalization. -/
theorem specialUnitary_neg_quarter_killing (X : specialUnitaryAlgebra J) :
    -(1 / 4 : ℝ) * LinearMap.trace ℝ _ (specialUnitaryAd X ∘ₗ specialUnitaryAd X) =
      ((Fintype.card J : ℝ) / 2) * hs (X : M)^2 := by
  obtain ⟨hskew,htr⟩ := (mem_specialUnitaryAlgebra (X : M)).mp X.2
  rw [specialUnitary_killing_trace, matrixAd_trace_skew_traceless _ hskew htr]
  ring

#print axioms specialUnitary_killing_trace
#print axioms specialUnitary_neg_quarter_killing

end
end SeparableVolume
