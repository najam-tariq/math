module

public import Witness.FieldDerived

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open ProjectiveFull

def out (K : Type) [Field K] (n : ℕ) :
    MulAut (PSL(n,K)) →* OuterAut (PSL(n,K)) := QuotientGroup.mk' _

def projectiveBasis (K : Type) [Field K] (n : ℕ) :
    PGL(n,K) →* MulAut (PSL(n,K)) :=
  ProjGenLinGroup.lift (basisAut K n) (MonoidHom.ext fun u => basis_scalar u)

def outerBasis (K : Type) [Field K] (n : ℕ) :
    (PGL(n,K) ⧸ (detClass K n).ker) →* OuterAut (PSL(n,K)) :=
  QuotientGroup.lift _ ((out K n).comp (projectiveBasis K n)) (by
    intro x hx
    rw [←ProjectiveFull.image] at hx
    obtain ⟨g,rfl⟩ := hx
    change out K n (basisAut K n (SpecialLinearGroup.toGL g))=1
    rw [basis_inner]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨project n g,rfl⟩)

abbrev Params (K : Type) [Field K] (n : ℕ) :=
  (PGL(n,K) ⧸ (detClass K n).ker) × (K ≃+* K) × Bool

def enumerateOuter (K : Type) [Field K] (n : ℕ) (x : Params K n) :=
  outerBasis K n x.1 * out K n (fieldAut n x.2.1) *
    (if x.2.2 then (out K n (graph K n))⁻¹ else 1)

theorem outer_surj [Finite K] (hn : 3≤n) : Function.Surjective (enumerateOuter K n) := by
  intro x
  obtain ⟨f,rfl⟩ := (show Function.Surjective (out K n) from QuotientGroup.mk'_surjective _) x
  rcases automorphism_cases hn f with ⟨g,σ,h⟩|⟨g,σ,h⟩
  · refine ⟨⟨QuotientGroup.mk (ProjGenLinGroup.mk g),σ,false⟩,?_⟩
    change out K n (basisAut K n g) * out K n (fieldAut n σ) * 1 = out K n f
    rw [mul_one,←map_mul,h]
  · refine ⟨⟨QuotientGroup.mk (ProjGenLinGroup.mk g),σ,true⟩,?_⟩
    change out K n (basisAut K n g) * out K n (fieldAut n σ) *
      (out K n (graph K n))⁻¹ = out K n f
    rw [←map_mul,←h,map_mul,mul_inv_cancel_right]

theorem outer_le [Finite K] (hn : 3≤n) :
    Nat.card (OuterAut (PSL(n,K))) ≤ 2*n*Nat.card (K ≃+* K) := by
  letI : NeZero n := ⟨by omega⟩
  letI : Finite (PGL(n,K)) := Finite.of_surjective ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective
  letI : Finite (K ≃+* K) := Finite.of_injective (fun σ : K ≃+* K => (σ : K → K)) DFunLike.coe_injective
  refine (Nat.card_le_card_of_surjective (enumerateOuter K n) (outer_surj hn)).trans ?_
  rw [Params,Nat.card_prod,Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide]
  have h := quotient_le (K:=K) (n:=n)
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

theorem outer_le_degree [Finite K] (hn : 3≤n) {p d : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K=p^d) : Nat.card (OuterAut (PSL(n,K))) ≤ 2*n*d := by
  simpa only [RankTwo.fieldAut_card_of_card_pow hK] using (outer_le (K:=K) hn)

#print axioms outer_surj
#print axioms outer_le_degree

end HS.AlmostSimple.FieldGeometry
