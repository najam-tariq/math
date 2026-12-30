import NT.MathematicalPhysics.Aklt.AlgebraicLocalObservables
import NT.MathematicalPhysics.Aklt.CubeAlgebraicRestriction

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

variable {X Y K : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq K] [Fintype K]

omit [DecidableEq X] [DecidableEq Y] in
theorem mem_mapped_support (e : X ≃ Y) (S : Finset X) (x : X) :
    x∈S ↔ e x∈S.map e.toEmbedding := (mem_map' e.toEmbedding).symm

omit [DecidableEq X] [DecidableEq Y] in
theorem map_support_subset (e : X ≃ Y) {S T : Finset X} (h : S⊆T) :
    S.map e.toEmbedding ⊆ T.map e.toEmbedding := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact mem_map_of_mem _ (h hx)

omit [DecidableEq X] [DecidableEq Y] in
private theorem mapped_support_eq (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) :
    S.map e.toEmbedding = T := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (mem_mapped_support e S x).symm.trans (h x)

/-- Relabel a finite basis configuration along a specified site
bijection, without changing any of its spin values. -/
def configRelabel (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) : Config K S ≃ Config K T :=
  (e.subtypeEquiv h).arrowCongr (Equiv.refl K)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq K] [Fintype K] in
@[simp] theorem configRelabel_apply_map (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) (w : Config K S) (x : S) :
    configRelabel e h w ⟨e x.val,(h x.val).mp x.property⟩ = w x := by
  change w ((e.subtypeEquiv h).symm ((e.subtypeEquiv h) x)) = _
  rw [Equiv.symm_apply_apply]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq K] [Fintype K] in
@[simp] theorem configRelabel_symm_at (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) (w : Config K T) (x : S) :
    (configRelabel e h).symm w x = w ⟨e x.val,(h x.val).mp x.property⟩ := rfl

/-- Relabel a local matrix by the exact permutation of its tensor
basis associated to the support bijection. -/
def relabelMatrix (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) (A : LocalMatrix K S) : LocalMatrix K T :=
  A.submatrix (configRelabel e h).symm (configRelabel e h).symm

omit [DecidableEq X] [DecidableEq Y] [Fintype K] in
@[simp] theorem relabelMatrix_one (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) :
    relabelMatrix e h (1 : LocalMatrix K S)=1 :=
  submatrix_one_equiv (configRelabel e h).symm

omit [DecidableEq K] in
@[simp] theorem relabelMatrix_mul (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) (A B : LocalMatrix K S) :
    relabelMatrix e h (A*B)=relabelMatrix e h A * relabelMatrix e h B :=
  (submatrix_mul_equiv _ _ (configRelabel e h).symm
    (configRelabel e h).symm (configRelabel e h).symm).symm

omit [DecidableEq X] [DecidableEq Y] [DecidableEq K] [Fintype K] in
@[simp] theorem relabelMatrix_adjoint (e : X ≃ Y) {S : Finset X} {T : Finset Y}
    (h : ∀ x, x∈S ↔ e x∈T) (A : LocalMatrix K S) :
    relabelMatrix e h Aᴴ = (relabelMatrix e h A)ᴴ :=
  (conjTranspose_submatrix _ _ _).symm

omit [Fintype K] in
theorem relabelMatrix_lift (e : X ≃ Y) {S T : Finset X} {S' T' : Finset Y}
    (hS : ∀ x, x∈S ↔ e x∈S') (hT : ∀ x, x∈T ↔ e x∈T')
    (h : S⊆T) (h' : S'⊆T') (A : LocalMatrix K S) :
    relabelMatrix e hT (lift h A) = lift h' (relabelMatrix e hS A) := by
  classical
  ext x y
  change lift h (_) ((configRelabel e hT).symm x) ((configRelabel e hT).symm y) =
    lift h' (relabelMatrix e hS A) x y
  simp only [lift_apply]
  have hp : (∀ t : T, t.val∉S → (configRelabel e hT).symm x t=(configRelabel e hT).symm y t) ↔
      ∀ t : T', t.val∉S' → x t=y t := by
    constructor
    · intro he t ht
      obtain ⟨u,rfl⟩ := (e.subtypeEquiv hT).surjective t
      exact he u (fun hu => ht ((hS u.val).mp hu))
    · intro he t ht
      exact he ((e.subtypeEquiv hT) t) (fun hu => ht ((hS t.val).mpr hu))
  by_cases he : ∀ t : T', t.val∉S' → x t=y t
  · rw [if_pos he,if_pos (hp.mpr he)]
    rfl
  · rw [if_neg he,if_neg (fun he' => he (hp.mp he'))]

/-- Pull back a state by relabeling the sites in each of its local
evaluations. All finite restrictions retain positivity and consistency. -/
noncomputable def AlgebraicState.pullback (ω : AlgebraicState Y K) (e : X ≃ Y) :
    AlgebraicState X K where
  localState S :=
    { eval :=
        { toFun := fun A => ω.evalLocal (S.map e.toEmbedding)
            (relabelMatrix e (mem_mapped_support e S) A)
          map_add' := fun A B => map_add (ω.localState (S.map e.toEmbedding)).eval _ _
          map_smul' := fun c A => map_smul (ω.localState (S.map e.toEmbedding)).eval _ _ }
      eval_one := by
        change (ω.localState _).eval (relabelMatrix e (mem_mapped_support e S) (1 : LocalMatrix K S))=1
        rw [relabelMatrix_one,(ω.localState _).eval_one]
      positive A := by
        change 0≤(ω.localState _).eval (relabelMatrix e (mem_mapped_support e S) (Aᴴ*A))
        rw [relabelMatrix_mul,relabelMatrix_adjoint]
        exact (ω.localState _).positive _ }
  compatible h A := by
    change ω.evalLocal _ (relabelMatrix e (mem_mapped_support e _) (lift h A)) =
      ω.evalLocal _ (relabelMatrix e (mem_mapped_support e _) A)
    rw [relabelMatrix_lift e _ _ h (map_support_subset e h)]
    exact ω.compatible _ _

theorem AlgebraicState.pullback_evalLocal (ω : AlgebraicState Y K) (e : X ≃ Y)
    {S : Finset X} {T : Finset Y} (h : ∀ x, x∈S ↔ e x∈T) (A : LocalMatrix K S) :
    (ω.pullback e).evalLocal S A = ω.evalLocal T (relabelMatrix e h A) := by
  have he := mapped_support_eq e h
  subst T
  rfl

#print axioms relabelMatrix_lift
#print axioms AlgebraicState.pullback
#print axioms AlgebraicState.pullback_evalLocal

end AKLT.LocalAlgebra
