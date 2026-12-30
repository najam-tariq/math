import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace McNewSetty

open Finset
open scoped BigOperators Finset

variable {A B I J : Type*}
variable [DecidableEq A] [DecidableEq B]
variable [Fintype A] [Fintype B]

/-- Mixed moduli (i,j) need not choose compatible residues as j or i
varies. Only a capacity bound for each side of each rectangle is used. -/
theorem mixed_varying_coverage_bound (U : Finset A) (V : Finset B)
    (S : Finset I) (T : Finset J) (a : I × J → Finset A) (b : I × J → Finset B)
    (ra : I → ℕ) (rb : J → ℕ) (R Q : ℕ)
    (hu : U.card+R=Fintype.card A) (hv : V.card+Q=Fintype.card B)
    (ha : (∑ i ∈ S, ra i)≤R) (hb : (∑ j ∈ T, rb j)≤Q)
    (hA : ∀ i ∈ S, ∀ j ∈ T, (U ∩ a (i,j)).card ≤ ra i)
    (hB : ∀ i ∈ S, ∀ j ∈ T, (V ∩ b (i,j)).card ≤ rb j) :
    ((univ \ (U ×ˢ V)) ∪
      (S ×ˢ T).biUnion (fun ij => (U ∩ a ij) ×ˢ (V ∩ b ij))).card
        ≤ Fintype.card B*R+Fintype.card A*Q := by
  have hrect :
      ((S ×ˢ T).biUnion (fun ij => (U ∩ a ij) ×ˢ (V ∩ b ij))).card ≤ R*Q := by
    apply card_biUnion_le.trans
    simp only [card_product,sum_product]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ T, ra i * rb j := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul (hA i hi j hj) (hB i hi j hj)
      _ = (∑ i ∈ S, ra i)*(∑ j ∈ T, rb j) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ R*Q := Nat.mul_le_mul ha hb
  refine (card_union_le _ _).trans ((Nat.add_le_add_left hrect _).trans ?_)
  have hc := card_sdiff_add_card_eq_card (subset_univ ((U ×ˢ V)))
  simp only [card_univ,card_product,Fintype.card_prod,← hu,← hv] at hc ⊢
  nlinarith only [hc]

#print axioms mixed_varying_coverage_bound

end McNewSetty
