module

public import Witness.ProjectiveFourThreePairsNormalize
public import Witness.ProjectiveFourThreeGraph

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

private theorem psl_outer_le_four : Nat.card (OuterAut (PSL(4,K))) ≤ 4 := by
  classical
  let P := PSL(4,K)
  let q := QuotientGroup.mk' (innerAut P)
  choose rep hrep using QuotientGroup.mk'_surjective (innerAut P)
  choose j s hA hB using psl_four_three_pair_forms
  have ht (g : P) : q (MulAut.conj g)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  let k (x : OuterAut P) : Fin 4 := j (rep x)
  have hi : Function.Injective k := by
    intro x y hxy
    have ha := (hA (rep x)).trans ((congrArg first hxy).trans (hA (rep y)).symm)
    have hb := (hB (rep x)).trans ((congrArg second hxy).trans (hB (rep y)).symm)
    have h := MulEquiv.toMonoidHom_injective (psl_pair_hom_ext _ _ ha hb)
    have he := congrArg q h
    rw [map_mul,map_mul,ht,ht,one_mul,one_mul] at he
    exact (hrep x).symm.trans (he.trans (hrep y))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective k hi

theorem psl_four_three_outer_card_dvd_four : Nat.card (OuterAut (PSL(4,K)))∣4 := by
  let q := QuotientGroup.mk' (innerAut (PSL(4,K)))
  have h2 : (q pslGraph)^2=1 := by rw [←map_pow,pslGraph_sq,map_one]
  have hne : q pslGraph≠1 := fun h =>
    psl_four_three_graph_not_inner ((QuotientGroup.eq_one_iff _).mp h)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho := orderOf_eq_prime h2 hne
  have hd : 2∣Nat.card (OuterAut (PSL(4,K))) := ho ▸ orderOf_dvd_natCard (q pslGraph)
  rcases hd with ⟨d,hd⟩
  letI : Finite (MulAut (PSL(4,K))) := Finite.of_injective (fun f => (f : PSL(4,K) → PSL(4,K)))
    DFunLike.coe_injective
  letI : Finite (OuterAut (PSL(4,K))) := inferInstanceAs
    (Finite ((MulAut (PSL(4,K))) ⧸ innerAut (PSL(4,K))))
  have hp : 0<Nat.card (OuterAut (PSL(4,K))) := Nat.card_pos
  have hc := psl_outer_le_four
  rw [hd] at hc hp ⊢
  have hlo : 1≤d := by omega
  have hup : d≤2 := by omega
  interval_cases d <;> decide

theorem pslFourThree_almostSimple_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(4,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G := by
  apply pslFourThree_extension_of_identification N e
  have hOut := Nat.card_congr (outerAutCongr e).toEquiv
  exact (quotient_card_dvd_outer N hC).trans (hOut.symm ▸ psl_four_three_outer_card_dvd_four)

#print axioms psl_four_three_graph_not_inner
#print axioms psl_four_three_outer_card_dvd_four
#print axioms pslFourThree_almostSimple_extension
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
