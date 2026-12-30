import NT.MathematicalPhysics.Aklt.TranslatedBondCounting
import NT.MathematicalPhysics.Aklt.DisjointLocalMatrices

open Complex Finset
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

variable {X Y K J : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq K] [Fintype K] [Fintype J]

/-- Convex combinations of genuine finite-support state functionals
remain positive, normalized, and compatible across supports. -/
noncomputable def AlgebraicState.mix (p : J → ℝ) (hp : ∀ j, 0≤p j)
    (hs : ∑ j, p j=1) (ω : J → AlgebraicState X K) : AlgebraicState X K where
  localState S :=
    { eval :=
        { toFun := fun A => ∑ j, (p j:ℂ)*(ω j).evalLocal S A
          map_add' := by
            intro A B
            simp [AlgebraicState.evalLocal,mul_add,sum_add_distrib]
          map_smul' := by
            intro c A
            simp only [AlgebraicState.evalLocal,map_smul,smul_eq_mul,Finset.mul_sum]
            exact sum_congr rfl (fun j _ => mul_left_comm _ _ _) }
      eval_one := by
        change (∑ j, (p j:ℂ)*(ω j).evalLocal S 1)=1
        simp only [AlgebraicState.evalLocal,MatrixState.eval_one,mul_one,←Complex.ofReal_sum,hs,Complex.ofReal_one]
      positive A := by
        apply sum_nonneg
        intro j _
        exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hp j,(Complex.ofReal_im _).symm⟩)
          (((ω j).localState S).positive A) }
  compatible h A := by
    change (∑ j, (p j:ℂ)*(ω j).evalLocal _ (lift h A))=∑ j, (p j:ℂ)*(ω j).evalLocal _ A
    simp only [AlgebraicState.evalLocal_lift]

@[simp] theorem AlgebraicState.mix_evalLocal (p : J → ℝ) (hp : ∀ j, 0≤p j)
    (hs : ∑ j, p j=1) (ω : J → AlgebraicState X K) (S : Finset X) (A : LocalMatrix K S) :
    (AlgebraicState.mix p hp hs ω).evalLocal S A = ∑ j, (p j:ℂ)*(ω j).evalLocal S A := rfl

theorem AlgebraicState.mix_pullback_evalLocal (p : J → ℝ) (hp : ∀ j, 0≤p j)
    (hs : ∑ j, p j=1) (ω : J → AlgebraicState Y K) (e : X ≃ Y)
    (S : Finset X) (A : LocalMatrix K S) :
    ((AlgebraicState.mix p hp hs ω).pullback e).evalLocal S A =
      ∑ j, (p j:ℂ)*((ω j).pullback e).evalLocal S A := by
  simp only [AlgebraicState.pullback_evalLocal _ e (mem_mapped_support e S),
    AlgebraicState.mix_evalLocal]

#print axioms AlgebraicState.mix
#print axioms AlgebraicState.mix_pullback_evalLocal

end AKLT.LocalAlgebra

namespace AKLT.CoarseRegion

open Site LocalAlgebra

attribute [local instance] siteDecEq

theorem algebraicGroundState_mix {J : Type*} [Fintype J] (d : ℕ) (p : J → ℝ)
    (hp : ∀ j, 0≤p j) (hs : ∑ j, p j=1) (ω : J → AKLTAlgebraicState d)
    (hG : ∀ j, IsAlgebraicGroundState d (ω j)) :
    IsAlgebraicGroundState d (AlgebraicState.mix p hp hs ω) := by
  intro S A
  dsimp only
  rw [AlgebraicState.mix_evalLocal]
  apply sum_nonneg
  intro j _
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hp j,(Complex.ofReal_im _).symm⟩) (hG j S A)

noncomputable def cubeTranslationAverage (d N : ℕ) (hN : 0<N) (ω : AKLTAlgebraicState d) :
    AKLTAlgebraicState d :=
  let C := cube d N
  let p : ↥C → ℝ := fun _ => ((C.card:ℝ)⁻¹)
  have hp (j : ↥C) : 0≤p j := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hpos : 0<(C.card:ℝ) := by
    have hc : 0<C.card := by
      change 0<(cube d N).card
      rw [cube_card]
      exact Nat.pow_pos hN
    exact_mod_cast hc
  have hs : ∑ j, p j=1 := by
    simp only [p,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  AlgebraicState.mix p hp hs (fun w => ω.pullback (translation (r:=8*(d+1)) w.val).toEquiv)

theorem cubeTranslationAverage_evalLocal (d N : ℕ) (hN : 0<N) (ω : AKLTAlgebraicState d)
    (S : Finset (Site d (8*(d+1)))) (A : PhysicalLocal d S) :
    (cubeTranslationAverage d N hN ω).evalLocal S A =
      ∑ w : ↥(cube d N), ((cube d N).card:ℂ)⁻¹ *
        (ω.pullback (translation (r:=8*(d+1)) w.val).toEquiv).evalLocal S A := by
  simp only [cubeTranslationAverage,AlgebraicState.mix_evalLocal,Complex.ofReal_inv,Complex.ofReal_natCast]

#print axioms algebraicGroundState_mix
#print axioms cubeTranslationAverage_evalLocal

end AKLT.CoarseRegion
