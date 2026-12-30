module

public import Witness.PolarKernel
public import Witness.ProjectiveRankTwoOuter
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {p d f : ℕ} [Finite V] [Finite K] [Fact p.Prime] [CharP K p]

instance finite_projective : Finite (P B) := inferInstanceAs (Finite (sp B ⧸ Subgroup.center (sp B)))

instance finite_outer : Finite (OuterAut (P B)) := by
  letI : Finite (MulAut (P B)) := Finite.of_injective (fun f : MulAut (P B) => (f : P B → P B))
    DFunLike.coe_injective
  exact inferInstanceAs (Finite ((MulAut (P B)) ⧸ innerAut (P B)))

theorem kernel_two (h : Setup B p) (hV : Nat.card V=Nat.card K^(2*d)) :
    Nat.card (outerSignature B h).ker ∣ 2 := by
  have hle := kernel_le B h hV
  have hp := Nat.card_pos (α:=(outerSignature B h).ker)
  rcases (show Nat.card (outerSignature B h).ker=1 ∨ Nat.card (outerSignature B h).ker=2 by omega)
    with he|he
  · exact he.symm ▸ one_dvd 2
  · exact he.symm ▸ dvd_refl 2

theorem outer_dvd (h : Setup B p) (hV : Nat.card V=Nat.card K^(2*d)) (hq : Nat.card K=p^f) :
    Nat.card (OuterAut (P B)) ∣ 2*f := by
  let s := outerSignature B h
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup s.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange s).toEquiv,mul_comm] at he
  rw [he]
  apply Nat.mul_dvd_mul (kernel_two B h hV)
  have hc : Nat.card (RingAut K)=f := RankTwo.fieldAut_card_of_card_pow hq
  rw [←hc]
  exact s.range.card_subgroup_dvd_card

theorem outer_solvable (h : Setup B p) (hV : Nat.card V=Nat.card K^(2*d)) :
    Group.IsSolvable (OuterAut (P B)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := outerSignature B h
  letI : IsCyclic s.ker := isCyclic_of_card_dvd_prime (kernel_two B h hV)
  letI : Group.IsSolvable s.ker := by
    letI := IsCyclic.commGroup (α:=s.ker)
    infer_instance
  letI : Group.IsSolvable (RingAut K) := by
    letI : Algebra (ZMod p) K := ZMod.algebra K p
    let lift (u : RingAut K) : K ≃ₐ[ZMod p] K := { u with
      commutes' := by
        intro x
        obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
        rw [map_intCast (algebraMap (ZMod p) K)]
        exact map_intCast u k }
    letI := IsCyclic.commGroup (α:=K ≃ₐ[ZMod p] K)
    exact Group.isSolvable_of_comm fun x y => congrArg AlgEquiv.toRingEquiv (mul_comm (lift x) (lift y))
  exact Group.isSolvable_of_ker_le_range s.ker.subtype s (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

#print axioms outer_dvd
#print axioms outer_solvable

end
end HS.AlmostSimple.Polar
