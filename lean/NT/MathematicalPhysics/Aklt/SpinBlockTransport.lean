import NT.MathematicalPhysics.Aklt.CubeSpinBlock
import NT.MathematicalPhysics.Aklt.FiniteSmoothing

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder ComplexConjugate Topology

namespace AKLT.LocalAlgebra

open FiniteTensor

variable {X Y K : Type*} [DecidableEq X] [DecidableEq Y] {S T : Finset X}

/-- Changing the ambient region on a single insertion just adds identities. -/
theorem lift_cartesianAt (h : S⊆T) (z : ℕ) (x : S) (a : Fin 3) :
    lift h (occupationCartesianOperator (z:=z) (cartesianAt x a)) =
      occupationCartesianOperator (z:=z) (cartesianAt (⟨x.val,h x.property⟩ : T) a) := by
  apply ofLocal_injective
  rw [ofLocal_lift]
  exact (cartesianObservable_eq_ofLocal S z x a).symm.trans
    (cartesianObservable_eq_ofLocal T z ⟨x.val,h x.property⟩ a)

omit [DecidableEq X] [DecidableEq Y] in
@[simp] theorem relabelMatrix_smul (e : X ≃ Y) {U : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈U) (c : ℂ) (A : LocalMatrix K S) :
    relabelMatrix e h (c • A)=c • relabelMatrix e h A := rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem relabelMatrix_sum (e : X ≃ Y) {U : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈U) {J : Type*} (s : Finset J) (A : J → LocalMatrix K S) :
    relabelMatrix e h (∑ j∈s, A j)=∑ j∈s, relabelMatrix e h (A j) := by
  ext i j
  simp only [relabelMatrix,Matrix.submatrix_apply,Matrix.sum_apply]

theorem relabelMatrix_cartesianAt (e : X ≃ Y) {U : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈U) (z : ℕ) (x : S) (a : Fin 3) :
    relabelMatrix e h (occupationCartesianOperator (z:=z) (cartesianAt x a)) =
      occupationCartesianOperator (z:=z) (cartesianAt ((e.subtypeEquiv h) x) a) := by
  rw [relabelMatrix_cartesian]
  apply congrArg (fun op : U → Option (Fin 3) => occupationCartesianOperator (z:=z) op)
  funext v
  obtain ⟨v,rfl⟩ := (e.subtypeEquiv h).surjective v
  simp [cartesianAt]

#print axioms lift_cartesianAt
#print axioms relabelMatrix_cartesianAt

end AKLT.LocalAlgebra

namespace AKLT.CoarseRegion

open Site FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

/-- A signed spin matrix in any finite physical support. -/
noncomputable def spinMatrixOn (d : ℕ) (T : Finset (Site d (8*(d+1)))) (x : T) (a : Fin 3) :
    PhysicalLocal d T :=
  (staggeredSign x.val:ℂ) • occupationCartesianOperator (cartesianAt x a)

theorem spinMatrixOn_adjoint (d : ℕ) (T : Finset (Site d (8*(d+1)))) (x : T) (a : Fin 3) :
    (spinMatrixOn d T x a)ᴴ=spinMatrixOn d T x a := by
  unfold spinMatrixOn
  rw [conjTranspose_smul,show star (staggeredSign x.val:ℂ)=(staggeredSign x.val:ℂ) from
    Complex.conj_ofReal _,occupationCartesianOperator_adjoint]

theorem cubeSpinBlock_adjoint (d M B : ℕ)
    (p : Fin B → PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3) :
    (cubeSpinBlock d M B p a)ᴴ=cubeSpinBlock d M B p a := by
  have hc : star ((B:ℂ)⁻¹)=(B:ℂ)⁻¹ := by simp [star_inv₀]
  unfold cubeSpinBlock
  rw [conjTranspose_smul,hc,conjTranspose_sum]
  congr 1
  exact sum_congr rfl (fun i _ => spinMatrixOn_adjoint d _ _ a)

theorem spinMatrixOn_squareValue_le (d : ℕ) (T : Finset (Site d (8*(d+1)))) (x : T)
    (a : Fin 3) (φ : MatrixState (Config (Fin (2*(d+1)+1)) T)) :
    squareValue φ (spinMatrixOn d T x a) ≤ spinSquareBound (2*(d+1)) := by
  have h := finite_cartesian_square_bound T (2*(d+1)) x a φ
  rw [squareValue,spinMatrixOn_adjoint,spinMatrixOn,smul_mul_smul]
  have hs : (staggeredSign x.val:ℂ)*(staggeredSign x.val:ℂ)=1 := by
    unfold staggeredSign
    split <;> norm_num
  rw [hs,one_smul]
  exact (le_abs_self _).trans h

theorem lift_spinMatrixOn (d : ℕ) {S T : Finset (Site d (8*(d+1)))} (h : S⊆T)
    (x : S) (a : Fin 3) :
    lift h (spinMatrixOn d S x a)=spinMatrixOn d T ⟨x.val,h x.property⟩ a := by
  unfold spinMatrixOn
  rw [lift_smul,lift_cartesianAt]

/-- After the color correction, every translated component in the
block is exactly the signed spin at the translated site, even when
the result is lifted into a larger support. -/
theorem signedSpin_translate_lift (d : ℕ) (w : Base d) {S U T : Finset (Site d (8*(d+1)))}
    (h : ∀ x, x∈S ↔ translate w x∈U) (g : U⊆T) (x : S) (a : Fin 3) :
    (translationSign w:ℂ) • lift g (relabelMatrix (translation w).toEquiv h (spinMatrixOn d S x a)) =
      spinMatrixOn d T ⟨translate w x.val,g ((h x.val).mp x.property)⟩ a := by
  unfold spinMatrixOn
  rw [relabelMatrix_smul,relabelMatrix_cartesianAt,lift_smul,lift_cartesianAt,smul_smul]
  change ((translationSign w:ℂ)*(staggeredSign x.val:ℂ)) •
      occupationCartesianOperator (cartesianAt _ a) =
    (staggeredSign (translate w x.val):ℂ) • occupationCartesianOperator (cartesianAt _ a)
  rw [staggeredSign_translate,ofReal_mul]
  rfl

/-- A color-corrected translated block has exactly the squared
expectation of the unshifted block in the corresponding pullback state. -/
theorem translated_cubeSpinBlock_squareValue (d M B : ℕ) (w : Base d)
    (p : Fin B → PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3)
    (ω : AKLTAlgebraicState d) {U T : Finset (Site d (8*(d+1)))}
    (h : ∀ x, x∈CubeSites d M ↔ translate w x∈U) (g : U⊆T) :
    squareValue (ω.localState T)
        ((translationSign w:ℂ) • lift g (relabelMatrix (translation w).toEquiv h (cubeSpinBlock d M B p a))) =
      ((ω.pullback (translation w).toEquiv).evalLocal (CubeSites d M)
        (cubeSpinBlock d M B p a * cubeSpinBlock d M B p a)).re := by
  rw [squareValue_smul_real,translationSign_sq,one_mul,squareValue,←lift_conjTranspose,
    ←relabelMatrix_adjoint,cubeSpinBlock_adjoint,←lift_mul,←relabelMatrix_mul]
  change (ω.evalLocal T (lift g _)).re=_
  rw [AlgebraicState.evalLocal_lift,AlgebraicState.pullback_evalLocal ω _ h]

#print axioms signedSpin_translate_lift
#print axioms translated_cubeSpinBlock_squareValue

end AKLT.CoarseRegion
