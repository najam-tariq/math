module

public import Mathlib
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two

import all TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType

@[expose] public section

namespace HS.Classified
noncomputable section
open TauCeti Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def centerQuotientCongr {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B :=
  QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)

/-- Coordinate order is immaterial after passing from the subgroup of GL to the
submonoid model and quotienting by the actual centers. -/
def symplectic (d : ℕ) (K : Type) [Field K] :
    GLSymplecticFin d K ⧸ Subgroup.center (GLSymplecticFin d K) ≃*
      symplecticGroup (Fin d) K ⧸ Subgroup.center (symplecticGroup (Fin d) K) :=
  centerQuotientCongr ((GLSymplecticFin.mulEquivGLSymplectic d K).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin d) K))

variable (q : PrimePower)
local instance : Fact q.p.Prime := ⟨q.prime_p⟩

theorem card_field : Nat.card (GaloisField q.p q.exponent) = q.card :=
  GaloisField.card _ _ q.exponent_pos.ne'

theorem linear (r : ℕ) (h : (LieTypeIndex.A r q).Valid) :
    Nonempty (ValidLieTypeIndex.Group ⟨.A r q, h⟩ ≃*
      PSL(r+1,GaloisField q.p q.exponent)) := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_A, GraphTwistedIndex.steinberg_A]
  exact ⟨(TypeALieIndex.projectiveSpecialLinearEquivGroup r q h).symm⟩

abbrev PSp (d : ℕ) (K : Type) [Field K] :=
  symplecticGroup (Fin d) K ⧸ Subgroup.center (symplecticGroup (Fin d) K)

theorem symplectic_two (h : (LieTypeIndex.B 2 q).Valid) :
    Nonempty (ValidLieTypeIndex.Group ⟨.B 2 q, h⟩ ≃*
      PSp 2 (GaloisField q.p q.exponent)) := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_B, GraphTwistedIndex.steinberg_B]
  exact ⟨(TypeB2LieIndex.of q h).projectiveSymplecticEquivGroup.symm.trans
    (symplectic _ _)⟩

theorem symplectic_many (r : ℕ) (h : (LieTypeIndex.C r q).Valid) :
    Nonempty (ValidLieTypeIndex.Group ⟨.C r q, h⟩ ≃*
      PSp r (GaloisField q.p q.exponent)) := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_C, GraphTwistedIndex.steinberg_C]
  have e := (TypeCLieIndex.of r q h).projectiveSymplecticEquivGroup.symm.trans
    (symplectic _ _)
  have castDim : ∀ {a b : ℕ}, a = b → PSp a (GaloisField q.p q.exponent) ≃*
      PSp b (GaloisField q.p q.exponent) := by
    rintro a b rfl
    exact MulEquiv.refl _
  exact ⟨e.trans (castDim ((TypeCLieIndex.of r q h).carrierRank_add_one))⟩

#print axioms linear
#print axioms symplectic_two
#print axioms symplectic_many

end

end HS.Classified
