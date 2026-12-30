module

public import Witness.QuadEightMap
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open Matrix Equiv
namespace HS.AlmostSimple.Quadratic.Eight
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (Q : QuadraticForm K E) (σ : Bit ≃+* K)


variable [Finite K] [Finite E]

def groupEquiv (hk : Nat.card K=2) (hs : Module.finrank K E=0) (ha : Q.Anisotropic) :
    Perm Label ≃* orth (form Q 3) := by
  letI := Fintype.ofFinite K
  let e : Bit ≃+* K := FiniteField.ringEquivOfCardEq (by
    rw [ZMod.card,←Nat.card_eq_fintype_card,hk])
  choose g hg using realize Q e
  have hi : Function.Injective g := by
    intro p q he
    exact unique_perm Q e (hg p) (by rw [he]; exact hg q)
  have hh : Nat.card (Perm Label)=Nat.card (orth (form Q 3)) := by
    rw [exact_order Q ha hs (by decide) (by simp),hk,Nat.card_eq_fintype_card,Fintype.card_perm,
      Fintype.card_fin]
    decide +kernel
  let h := (Nat.bijective_iff_injective_and_card g).mpr ⟨hi,hh⟩
  refine { Equiv.ofBijective g h with map_mul' := ?_ }
  intro p r
  change g (p*r)=g p*g r
  obtain ⟨s,hs⟩ := h.2 (g p*g r)
  have he : s = p*r := unique_perm Q e (hg s) (by rw [hs]; exact Acts.compose Q e (hg p) (hg r))
  rw [←he,hs]

#print axioms groupEquiv

end
end HS.AlmostSimple.Quadratic.Eight
