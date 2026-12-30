import NT.MathematicalPhysics.Aklt.LocalRelabel
import NT.MathematicalPhysics.Aklt.CubeFrustrationFree

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.LocalAlgebra

open FiniteTensor SpinCasimir

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] {S : Finset X} {T : Finset Y}

omit [DecidableEq X] [DecidableEq Y] in
private theorem upKey_configRelabel (e : X ≃ Y) (h : ∀ x, x∈S ↔ e x∈T) (z : ℕ)
    (w : RawWord T z) :
    upKey ((configRelabel e h (K:=Word (Fin z))).symm w) =
      (configRelabel e h (K:=Fin (z+1))).symm (upKey w) := rfl

section Ordered

variable [LinearOrder (↥S)] [LinearOrder (↥T)]

omit [DecidableEq X] [DecidableEq Y] in
private theorem occupationScale_configRelabel (e : X ≃ Y) (h : ∀ x, x∈S ↔ e x∈T)
    (z : ℕ) (a : Occupancy T z) :
    occupationScale ((configRelabel e h).symm a) = occupationScale a := by
  simp only [occupationScale_prod]
  exact Fintype.prod_equiv (e.subtypeEquiv h) _ _ (fun x => rfl)

omit [DecidableEq X] [DecidableEq Y] in
theorem occupationEmbedding_relabel (e : X ≃ Y) (h : ∀ x, x∈S ↔ e x∈T) (z : ℕ) :
    (occupationEmbedding (↥S) z).submatrix (configRelabel (K:=Word (Fin z)) e h).symm
      (configRelabel (K:=Fin (z+1)) e h).symm = occupationEmbedding (↥T) z := by
  classical
  ext w a
  simp only [Matrix.submatrix_apply,occupationEmbedding,upKey_configRelabel,
    occupationScale_configRelabel,(configRelabel (K:=Fin (z+1)) e h).symm.injective.eq_iff]

private theorem compress_reindex {R R' H H' : Type*} [Fintype R] [Fintype R']
    (r : R' ≃ R) (o : H' ≃ H) (J : Matrix R H ℂ) (A : Matrix R R ℂ) :
    (Jᴴ * A * J).submatrix o o =
      (J.submatrix r o)ᴴ * (A.submatrix r r) * (J.submatrix r o) := by
  rw [←submatrix_mul_equiv _ _ o r o,←submatrix_mul_equiv _ _ o r r,conjTranspose_submatrix]

omit [DecidableEq X] [DecidableEq Y] in
theorem relabelMatrix_compressOccupation (e : X ≃ Y) (h : ∀ x, x∈S ↔ e x∈T) (z : ℕ)
    (A : LocalMatrix (Word (Fin z)) S) :
    relabelMatrix e h (compressOccupation (V:=↥S) (z:=z) A) =
      compressOccupation (V:=↥T) (z:=z) (relabelMatrix e h A) := by
  let r := (configRelabel (K:=Word (Fin z)) e h).symm
  let o := (configRelabel (K:=Fin (z+1)) e h).symm
  let J := occupationEmbedding (↥S) z
  have he := @compress_reindex _ _ _ _
    (rawWordFintype (↥S) z) (rawWordFintype (↥T) z) r o J A
  rw [show J.submatrix r o = occupationEmbedding (↥T) z from occupationEmbedding_relabel e h z] at he
  exact he

end Ordered

omit [DecidableEq X] [DecidableEq Y] in
theorem relabelMatrix_cartesian (e : X ≃ Y) (h : ∀ x, x∈S ↔ e x∈T)
    (z : ℕ) (op : (↥S) → Option (Fin 3)) :
    relabelMatrix e h (occupationCartesianOperator (z:=z) op) =
      occupationCartesianOperator (z:=z) (op ∘ (e.subtypeEquiv h).symm) := by
  ext i j
  exact Fintype.prod_equiv (e.subtypeEquiv h) _ _ (fun x => by
    simp only [Function.comp_apply,Equiv.symm_apply_apply,configRelabel_symm_at]
    rfl)

omit [DecidableEq X] [DecidableEq Y] in
theorem singleton_relabel (e : X ≃ Y) (x : X) (v : X) :
    v∈({x} : Finset X) ↔ e v∈({e x} : Finset Y) := by simp

theorem pair_relabel (e : X ≃ Y) (x y : X) (v : X) :
    v∈pairSupport x y ↔ e v∈pairSupport (e x) (e y) := by simp [pairSupport]

theorem relabelMatrix_rawPairOn (e : X ≃ Y) (x y : X) (z : ℕ) :
    relabelMatrix e (pair_relabel e x y) (rawPairOn x y z) = rawPairOn (e x) (e y) z := rfl

theorem relabelMatrix_physicalPairOn (e : X ≃ Y) (x y : X) (z : ℕ) :
    relabelMatrix e (pair_relabel e x y) (physicalPairOn x y z) =
      physicalPairOn (e x) (e y) z := by
  unfold physicalPairOn
  rw [relabelMatrix_compressOccupation, relabelMatrix_rawPairOn]

theorem AlgebraicState.pullback_expect_cartesian (e : X ≃ Y) (z : ℕ)
    (ω : AlgebraicState Y (Fin (z+1))) (x : X) (a : Fin 3) :
    (ω.pullback e).expect (cartesianObservable z x a) =
      ω.expect (cartesianObservable z (e x) a) := by
  unfold cartesianObservable
  rw [AlgebraicState.expect_ofLocal,AlgebraicState.expect_ofLocal]
  change (ω.pullback e).evalLocal ({x} : Finset X) _ = ω.evalLocal ({e x} : Finset Y) _
  rw [AlgebraicState.pullback_evalLocal ω e (singleton_relabel e x),relabelMatrix_cartesian]
  rfl

theorem AlgebraicState.pullback_expect_cartesianPair (e : X ≃ Y) (z : ℕ)
    (ω : AlgebraicState Y (Fin (z+1))) (x y : X) (a b : Fin 3) :
    (ω.pullback e).expect (cartesianPairObservable z x y a b) =
      ω.expect (cartesianPairObservable z (e x) (e y) a b) := by
  unfold cartesianPairObservable
  rw [AlgebraicState.expect_ofLocal,AlgebraicState.expect_ofLocal]
  change (ω.pullback e).evalLocal (pairSupport x y) _ = ω.evalLocal (pairSupport (e x) (e y)) _
  rw [AlgebraicState.pullback_evalLocal ω e (pair_relabel e x y),relabelMatrix_cartesian]
  apply congrArg (fun op : (↥(pairSupport (e x) (e y))) → Option (Fin 3) =>
    ω.evalLocal (pairSupport (e x) (e y)) (occupationCartesianOperator op))
  funext u
  obtain ⟨v,rfl⟩ := (e.subtypeEquiv (pair_relabel e x y)).surjective u
  simp

#print axioms relabelMatrix_compressOccupation
#print axioms relabelMatrix_physicalPairOn
#print axioms AlgebraicState.pullback_expect_cartesian
#print axioms AlgebraicState.pullback_expect_cartesianPair

end AKLT.LocalAlgebra
