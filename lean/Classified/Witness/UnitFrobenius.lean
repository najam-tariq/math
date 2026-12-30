module

public import Witness.UnitRatios
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem extend_field [Finite K] (h : FieldSize K q) (φ : RingAut (RealPart K)) :
    ∃ σ : RingAut K, ∀ r : RealPart K, σ r.val=(φ r).val := by
  obtain ⟨l,hl,hc,_⟩ := char_dvd h
  letI : Fact l.Prime := ⟨hl⟩
  letI : CharP K l := hc
  letI : Algebra (ZMod l) (RealPart K) := ZMod.algebra _ l
  let g : (RealPart K) ≃ₐ[ZMod l] (RealPart K) := { φ with
    commutes' := by
      intro z
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
      rw [map_intCast]
      exact map_intCast φ k }
  obtain ⟨i,hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod l) l (RealPart K) g
  refine ⟨iterateFrobeniusEquiv K l i, fun r => ?_⟩
  have he := hi r
  rw [Nat.card_eq_fintype_card,ZMod.card] at he
  exact congrArg Subtype.val he.symm

#print axioms extend_field

end
end HS.AlmostSimple.Hermitian
