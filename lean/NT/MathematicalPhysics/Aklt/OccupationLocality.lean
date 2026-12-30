import NT.MathematicalPhysics.Aklt.OccupationDensityBridge

open Complex Finset Matrix
open scoped BigOperators Matrix Kronecker ComplexConjugate

namespace AKLT.LocalAlgebra

open FiniteTensor SpinCasimir

variable {X : Type*} [DecidableEq X] {S T : Finset X}

/-- The sites of T lying in S are indexed by the same subtype as S,
including when the finite region orders were chosen independently. -/
private def insideEquiv (h : S⊆T) : (↥S) ≃ {t : T // t.val ∈ S} where
  toFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem upKey_paste {z : ℕ} (u : RawWord S z) (v : RawWord (Outside S T) z) :
    (upKey (paste u v) : Occupancy T z) = paste (upKey u) (upKey v) := by
  funext x
  by_cases hx : x.val∈S <;> simp [upKey,occupation,paste,hx]

variable [LinearOrder (↥S)] [LinearOrder (↥T)] [LinearOrder (Outside S T)]

theorem occupationScale_paste (h : S⊆T) {z : ℕ}
    (u : Occupancy S z) (v : Occupancy (Outside S T) z) :
    occupationScale (paste u v : Occupancy T z) = occupationScale u * occupationScale v := by
  simp only [occupationScale_prod]
  let f (x : T) : ℝ := coherentScale z (paste u v x)
  have h₁ : (∏ x : ↥S, coherentScale z (u x)) = ∏ x : {t : T // t.val∈S}, f x.val :=
    Fintype.prod_equiv (insideEquiv h) _ _ (fun x => by simp [f,insideEquiv,paste,x.property])
  have h₂ : (∏ x : Outside S T, coherentScale z (v x)) = ∏ x : Outside S T, f x.val :=
    prod_congr rfl (fun x _ => by simp [f,paste,x.property])
  rw [h₁,h₂]
  exact (Fintype.prod_subtype_mul_prod_subtype (fun x : T => x.val∈S) f).symm

private def rawSplit (h : S⊆T) (z : ℕ) :
    RawWord T z ≃ RawWord S z × RawWord (Outside S T) z :=
  configSplit h

private def occupationSplit (h : S⊆T) (z : ℕ) :
    Occupancy T z ≃ Occupancy S z × Occupancy (Outside S T) z :=
  configSplit h

/-- The normalized occupation embedding is a literal tensor product
across an arbitrary split support. -/
theorem occupationEmbedding_submatrix_split (h : S⊆T) (z : ℕ) :
    (occupationEmbedding (↥T) z).submatrix (rawSplit h z).symm (occupationSplit h z).symm =
      occupationEmbedding (↥S) z ⊗ₖ occupationEmbedding (Outside S T) z := by
  classical
  ext p q
  rcases p with ⟨u,v⟩
  rcases q with ⟨a,b⟩
  change occupationEmbedding (↥T) z (paste u v) (paste a b) =
    occupationEmbedding (↥S) z u a * occupationEmbedding (Outside S T) z v b
  have he : paste (upKey u) (upKey v) = (paste a b : Occupancy T z) ↔
      upKey u=a ∧ upKey v=b := by
    change (occupationSplit h z).symm (upKey u,upKey v)=(occupationSplit h z).symm (a,b) ↔ _
    rw [(occupationSplit h z).symm.injective.eq_iff,Prod.mk.injEq]
  simp only [occupationEmbedding,upKey_paste,he,occupationScale_paste h,ofReal_mul]
  by_cases ha : upKey u=a <;> by_cases hb : upKey v=b <;>
    simp [ha,hb,_root_.mul_inv_rev,mul_comm]

private theorem compress_split
    {R H R₁ R₂ H₁ H₂ : Type*}
    [Fintype R] [Fintype R₁] [Fintype R₂] [DecidableEq R₂] [DecidableEq H₂]
    (r : R₁×R₂ ≃ R) (o : H₁×H₂ ≃ H) (J : Matrix R H ℂ)
    (J₁ : Matrix R₁ H₁ ℂ) (J₂ : Matrix R₂ H₂ ℂ)
    (A : Matrix R R ℂ) (A₁ : Matrix R₁ R₁ ℂ)
    (hJ : J.submatrix r o = J₁ ⊗ₖ J₂)
    (hA : A.submatrix r r = A₁ ⊗ₖ (1 : Matrix R₂ R₂ ℂ))
    (hI : ∀ i j, (J₂ᴴ*J₂) i j=if i=j then 1 else 0) :
    (Jᴴ*A*J).submatrix o o = (J₁ᴴ*A₁*J₁) ⊗ₖ (1 : Matrix H₂ H₂ ℂ) := by
  have hAdj : Jᴴ.submatrix o r = (J₁ ⊗ₖ J₂)ᴴ := by rw [←conjTranspose_submatrix,hJ]
  rw [←submatrix_mul_equiv _ _ o r o,←submatrix_mul_equiv _ _ o r r,
    hAdj,hA,hJ,conjTranspose_kronecker,←mul_kronecker_mul,←mul_kronecker_mul]
  have hI' : J₂ᴴ*J₂=1 := by
    ext i j
    rw [hI,Matrix.one_apply]
  rw [Matrix.mul_one,hI']

@[implicit_reducible] private def finiteRawWord (V : Type*) [Fintype V] [LinearOrder V] (z : ℕ) :
    Fintype (RawWord V z) := inferInstance

set_option maxHeartbeats 600000 in
/-- Compression to the physical spin space commutes with adding
identity factors on spectator sites. -/
theorem compressOccupation_lift (h : S⊆T) (z : ℕ) (A : LocalMatrix (Word (Fin z)) S) :
    compressOccupation (V:=↥T) (z:=z) (lift (K:=Word (Fin z)) h A) =
      lift (K:=Fin (z+1)) h (compressOccupation (V:=↥S) (z:=z) A) := by
  let r := (rawSplit h z).symm
  let o := (occupationSplit h z).symm
  let B := compressOccupation (V:=↥S) (z:=z) A
  have hr : (lift h A).submatrix r r = A ⊗ₖ (1 : Matrix (RawWord (Outside S T) z)
      (RawWord (Outside S T) z) ℂ) := by
    ext p q
    change (A ⊗ₖ (1 : Matrix (RawWord (Outside S T) z) (RawWord (Outside S T) z) ℂ))
      ((rawSplit h z) (r p)) ((rawSplit h z) (r q)) = _
    simp [r]
  have ho : (lift h B).submatrix o o = B ⊗ₖ (1 : Matrix (Occupancy (Outside S T) z)
      (Occupancy (Outside S T) z) ℂ) := by
    ext p q
    change (B ⊗ₖ (1 : Matrix (Occupancy (Outside S T) z) (Occupancy (Outside S T) z) ℂ))
      ((occupationSplit h z) (o p)) ((occupationSplit h z) (o q)) = _
    simp [o]
  have hJ := occupationEmbedding_submatrix_split h z
  let W := Outside S T
  let J := occupationEmbedding W z
  have hI : letI := finiteRawWord W z
      ∀ (i j : Occupancy W z), (Jᴴ*J) i j = if i=j then 1 else 0 := by
    intro i j
    have he := congrFun (congrFun (occupationEmbedding_isometry W z) i) j
    by_cases h : i=j <;> simpa [Matrix.one_apply,h,J] using he
  have he := @compress_split (RawWord (↥T) z) (Occupancy (↥T) z)
    (RawWord (↥S) z) (RawWord W z) (Occupancy (↥S) z) (Occupancy W z)
    (finiteRawWord (↥T) z) (finiteRawWord (↥S) z) (finiteRawWord W z)
    inferInstance inferInstance r o (occupationEmbedding (↥T) z) (occupationEmbedding (↥S) z)
    J (lift h A) A hJ hr hI
  have eq : (compressOccupation (V:=↥T) (z:=z) (lift h A)).submatrix o o =
      (lift h B).submatrix o o := he.trans ho.symm
  ext x y
  obtain ⟨p,rfl⟩ := o.surjective x
  obtain ⟨q,rfl⟩ := o.surjective y
  exact congrFun (congrFun eq p) q

#print axioms occupationEmbedding_submatrix_split
#print axioms compressOccupation_lift

end AKLT.LocalAlgebra
