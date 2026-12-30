module

public import Witness.QuadAmbient

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open BinaryMass FieldRankOne

theorem room {d n m : ℕ} (hd : 3≤d) (hn : n≤2*d+2) (hm : 100 ≤ m)
    (hb : 5*(d-1) < m) : n*(n+1)+2 ≤ (d-1)*(m+1) := by
  obtain ⟨r,rfl⟩ : ∃ r, d=r+3 := ⟨d-3,by omega⟩
  have h1 := Nat.mul_le_mul hn (Nat.add_le_add_right hn 1)
  rw [show r+3-1=r+2 by omega] at hb ⊢
  by_cases h : r≤16
  · nlinarith [Nat.mul_le_mul_left r h]
  nlinarith [Nat.mul_le_mul_left r (by omega : 17≤r)]

theorem prime_count {d n m r q : ℕ} (hd : 3≤d) (hn : n≤2*d+2) (hm : 100 ≤ m)
    (hq : 32≤q) (hr : r∣linearSize q n) (hu : q^(d-1)<2^m) :
    20*(largePrimes r).card ≤ m*(m+1) := by
  have he : 5*(d-1) < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hq _).trans_lt hu
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  refine (large_power (by omega) hr).trans ?_
  refine (Nat.pow_le_pow_right (by omega : 0<q) (room hd hn hm he)).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left hu.le _

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)


theorem large_extension [Finite K] [Finite E] {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] [Group.IsSolvable (G ⧸ N)]
    (e : N ≃* POmega Q d) (hd : 3≤d) (he : Module.finrank K E ≤ 2)
    (hq : 32≤Nat.card K) (hm : 100 ≤ bits (Nat.card K) d)
    (ht : Nat.card (G ⧸ N) ≤ bits (Nat.card K) d ^ 2) : CosetIndexRepetition G := by
  have hpos : Nat.card K^(d-1)≠0 := pow_ne_zero _ (by omega)
  apply solvable_degree_extension N (index_bound Q e hd) hm (Nat.log2_self_le hpos) _ ht
  rw [Nat.card_congr e.toEquiv]
  exact prime_count hd (by omega : 2*d+Module.finrank K E≤2*d+2) hm hq
    (ambient_size Q d) Nat.lt_log2_self

theorem large_repetition [Finite K] [Finite E] [IsSimpleGroup (POmega Q d)]
    (hd : 3≤d) (he : Module.finrank K E ≤ 2)
    (hq : 32≤Nat.card K) (hm : 100 ≤ bits (Nat.card K) d) :
    CosetIndexRepetition (POmega Q d) := by
  let N : Subgroup (POmega Q d) := ⊤
  letI : IsSimpleGroup N := Subgroup.topEquiv.isSimpleGroup
  letI : Subsingleton (POmega Q d ⧸ N) :=
    (Nat.card_eq_one_iff_unique.mp (show N.index=1 from Subgroup.index_eq_one.mpr rfl)).1
  letI : Group.IsSolvable (POmega Q d ⧸ N) := Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
  apply large_extension Q N Subgroup.topEquiv hd he hq hm
  rw [Nat.card_unique]
  exact Nat.one_le_pow _ _ (by omega)

#print axioms large_extension
#print axioms large_repetition

end
end HS.AlmostSimple.Quadratic
