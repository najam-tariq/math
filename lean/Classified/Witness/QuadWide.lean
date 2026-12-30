module

public import Witness.QuadRoom

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open FieldRankOne

def limit (q d : ℕ) := 2*q^(2*d-4)
def lengthBits (q d : ℕ) := (limit q d).log2+1

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)


variable [Finite K] [Finite E]

theorem strong_index {X : Type} [Group X] [IsSimpleGroup X]
    (e : X ≃* POmega Q d) (hd : 3≤d) (H : Subgroup X) (hH : H≠⊤) :
    limit (Nat.card K) d ≤ H.index :=
  transfer_index e (strong_degree Q hd) H hH

theorem wide_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N] [Group.IsSolvable (G ⧸ N)]
    (e : N ≃* POmega Q d) (hd : 3≤d) (he : Module.finrank K E ≤ 2)
    (hm : 100 ≤ lengthBits (Nat.card K) d)
    (ht : Nat.card (G ⧸ N) ≤ lengthBits (Nat.card K) d ^ 2) : CosetIndexRepetition G := by
  have hq : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpos : limit (Nat.card K) d≠0 := by unfold limit; positivity
  apply solvable_degree_extension N (strong_index Q e hd) hm (Nat.log2_self_le hpos) _ ht
  rw [Nat.card_congr e.toEquiv]
  exact peak_count hd (Nat.le_add_right _ (Module.finrank K E)) (by omega) hm hq (ambient_size Q d)
    ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans_lt Nat.lt_log2_self)

theorem wide_extension_repetition {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (e : N ≃* POmega Q d) (hd : 3≤d) (he : Module.finrank K E ≤ 2)
    (hm : 100 ≤ lengthBits (Nat.card K) d)
    (ht : Nat.card (G ⧸ N) ≤ lengthBits (Nat.card K) d ^ 2)
    (hQ : CosetIndexRepetition (G ⧸ N)) : CosetIndexRepetition G := by
  have hq : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpos : limit (Nat.card K) d≠0 := by unfold limit; positivity
  apply repetition_degree_extension N hQ (strong_index Q e hd) hm (Nat.log2_self_le hpos) _ ht
  rw [Nat.card_congr e.toEquiv]
  exact peak_count hd (Nat.le_add_right _ (Module.finrank K E)) (by omega) hm hq (ambient_size Q d)
    ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans_lt Nat.lt_log2_self)

theorem wide_simple [IsSimpleGroup (POmega Q d)]
    (hd : 3≤d) (he : Module.finrank K E ≤ 2)
    (hm : 100 ≤ lengthBits (Nat.card K) d) : CosetIndexRepetition (POmega Q d) := by
  let N : Subgroup (POmega Q d) := ⊤
  letI : IsSimpleGroup N := Subgroup.topEquiv.isSimpleGroup
  letI : Subsingleton (POmega Q d ⧸ N) :=
    (Nat.card_eq_one_iff_unique.mp (show N.index=1 from Subgroup.index_eq_one.mpr rfl)).1
  letI : Group.IsSolvable (POmega Q d ⧸ N) := Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
  apply wide_extension Q N Subgroup.topEquiv hd he hm
  rw [Nat.card_unique]
  exact Nat.one_le_pow _ _ (by omega)

theorem high_simple [IsSimpleGroup (POmega Q d)] (hd : 51≤d)
    (he : Module.finrank K E ≤ 2) : CosetIndexRepetition (POmega Q d) := by
  apply wide_simple Q (by omega) he
  have hq : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hx : 2^99 ≤ limit (Nat.card K) d := by
    rw [limit,show (2:ℕ)^99=2*2^98 by rw [←pow_succ']]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq 98).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  exact Nat.succ_le_succ ((Nat.le_log2 (by unfold limit; positivity)).mpr hx)

#print axioms strong_index
#print axioms wide_extension
#print axioms wide_extension_repetition
#print axioms wide_simple
#print axioms high_simple

end
end HS.AlmostSimple.Quadratic
