module

public import Witness.EvenKernel
public import Witness.FieldDerived

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open scoped commutatorElement

variable [CharP K 2] [Finite K] [Finite V] {v u : V}

theorem even_outer_dvd (h : B.pair v u=1) (hd : 2 ∣ Nat.card V)
    {f : ℕ} (hq : Nat.card K=2^f) : Nat.card (OuterAut (sp B)) ∣ 2*f := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change (innerAut (sp B)).index ∣ _
  rw [←ev_ker B (first_ne B h),Subgroup.index_map,Subgroup.ker_subtype,sup_bot_eq,
    Subgroup.range_subtype,Subgroup.index_ker,mul_comm]
  apply Nat.mul_dvd_mul
  · rcases ev_index_cases B h hd with he|he <;> rw [he]
    decide
  · have hc : Nat.card (RingAut K)=f := RankTwo.fieldAut_card_of_card_pow hq
    rw [←hc]
    exact Subgroup.card_subgroup_dvd_card _

theorem even_solvable (h : B.pair v u=1) (hd : 2 ∣ Nat.card V) :
    Group.IsSolvable (OuterAut (sp B)) := by
  have h1 : Subgroup.derivedSeries (MulAut (sp B)) 1 ≤ good B := by
    rcases ev_index_cases B h hd with he|he
    · rw [Subgroup.index_eq_one.mp he]; exact le_top
    obtain ⟨t,_,ht⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp he
    exact FieldGeometry.two_cosets _ t fun x => (ht x).symm
  have h2 : Subgroup.derivedSeries (MulAut (sp B)) 2 ≤ innerAut (sp B) := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    let X : good B := ⟨x,h1 hx⟩
    let Y : good B := ⟨y,h1 hy⟩
    let s := evSig B (first_ne B h)
    apply ev_kernel_le B (first_ne B h) ⁅X,Y⁆
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact FieldGeometry.ring_comm (s X) (s Y)
  refine ⟨2,?_⟩
  have hs := map_derivedSeries_eq (QuotientGroup.mk'_surjective (innerAut (sp B))) 2
  refine hs.symm.trans ?_
  apply bot_unique
  rintro _ ⟨a,ha,rfl⟩
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr (h2 ha))

#print axioms even_outer_dvd
#print axioms even_solvable

end
end HS.AlmostSimple.Polar
