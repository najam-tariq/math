module

public import Witness.AlternatingBlockIndexBound
public import Witness.AlternatingIntransitiveOrders
public import Witness.Bochert.Base

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm MulAction

theorem alternating_primitive_index_factorial {X : Type*}
    [Fintype X] [DecidableEq X] [Nontrivial X] (H : Subgroup (alternatingGroup X))
    (ht : H ≠ ⊤) [IsPreprimitive H X] :
    ((Nat.card X+1)/2).factorial ≤ 2*H.index := by
  let A := alternatingGroup X
  let K := H.map A.subtype
  have hle : K ≤ A := Subgroup.map_subtype_le H
  let f : H →* K := A.subtype.subgroupMap H
  let fX : X →ₑ[f] X := ⟨id,fun _ _ => rfl⟩
  have hprim : IsPreprimitive K X :=
    IsPreprimitive.of_surjective (f := fX) Function.surjective_id
  have hA : ¬ A ≤ K := by
    intro he
    apply ht
    apply Subgroup.map_injective A.subtype_injective
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact le_antisymm hle he
  have hrel : K.relIndex A = H.index := by
    change ((H.map A.subtype).comap A.subtype).index = H.index
    rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective H]
  have hidx := Subgroup.relIndex_mul_index hle
  rw [hrel,alternatingGroup.index_eq_two] at hidx
  rw [mul_comm, hidx, Nat.card_eq_fintype_card]
  exact Lemmata.SmallIndex.Proof.factorial_le_index_of_isPreprimitive hprim hA

private theorem factorial_beats_cube {r : ℕ} (hr : 10 ≤ r) :
    16*r^3 < 3*r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    rw [Nat.factorial_succ,mul_left_comm 3]
    calc
      16*(r+1)^3 ≤ 16*(3*r^3) :=
        Nat.mul_le_mul_left _ (cube_succ_le_three r (by omega))
      _ = 3*(16*r^3) := by ring
      _ ≤ (r+1)*(16*r^3) := Nat.mul_le_mul_right _ (by omega)
      _ < (r+1)*(3*r.factorial) := Nat.mul_lt_mul_of_pos_left ih (by omega)

private theorem primitive_cubic_bound {n j : ℕ} (hn : 19 ≤ n)
    (hj : ((n+1)/2).factorial ≤ 2*j) : n^3 < 3*j := by
  let r := (n+1)/2
  have hr : 10 ≤ r := by dsimp [r]; omega
  have hpow := Nat.pow_le_pow_left (show n ≤ 2*r by dsimp [r]; omega) 3
  rw [mul_pow] at hpow
  norm_num at hpow
  have hf := factorial_beats_cube hr
  change r.factorial ≤ 2*j at hj
  omega

theorem choose_four_cubic_bound {n : ℕ} (hn : 19 ≤ n) :
    n^3 < 3*n.choose 4 := by
  have hp : 24*n.choose 4 = n*(n-1)*(n-2)*(n-3) := by
    have h₄ : n.choose 4*4 = n.choose 3*(n-3) := Nat.choose_succ_right_eq n 3
    have h₃ : n.choose 3*3 = n.choose 2*(n-2) := Nat.choose_succ_right_eq n 2
    have h₂ : n.choose 2*2 = n.choose 1*(n-1) := Nat.choose_succ_right_eq n 1
    calc
      _ = 6*(n.choose 4*4) := by ring
      _ = (2*(n.choose 3*3))*(n-3) := by rw [h₄]; ring
      _ = (n.choose 2*2)*(n-2)*(n-3) := by rw [h₃]; ring
      _ = _ := by rw [h₂,Nat.choose_one_right]
  have hpow := Nat.pow_le_pow_left (show 4*n ≤ 5*(n-3) by omega) 3
  simp only [mul_pow] at hpow
  norm_num at hpow
  have hₙ : 19*n^2 ≤ n^3 := calc
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ hn
    _ = _ := by ring
  have h₁ : 8*n^2 < (n-3)^3 := by
    have hpos : 0 < n^2 := by positivity
    omega
  have h₂ : (n-3)^3 ≤ (n-1)*(n-2)*(n-3) := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have h := Nat.mul_lt_mul_of_pos_left (h₁.trans_le h₂) (show 0<n by omega)
  have hl : n*(8*n^2) = 8*n^3 := by ring
  have hr : n*((n-1)*(n-2)*(n-3)) = 24*n.choose 4 := by rw [hp]; ring
  rw [hl,hr] at h
  omega

/-- Garonzi–Margolis Lemma 3.1, for the actual alternating group. The
primitive case uses the locally ported Bochert proof instead of the
exponential order estimate. Multiplying by three keeps the cutoff exact. -/
theorem alternating_maximal_cubic_dichotomy {X : Type*}
    [Fintype X] [DecidableEq X] [Nontrivial X] (hX : 19 ≤ Nat.card X)
    (H : Subgroup (alternatingGroup X)) (hH : IsCoatom H) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ H.index = (Nat.card X).choose k) ∨
      (Nat.card X)^3 < 3*H.index := by
  by_cases hp : IsPreprimitive H X
  · letI := hp
    exact Or.inr (primitive_cubic_bound hX (alternating_primitive_index_factorial H hH.1))
  by_cases ht : IsPretransitive H X
  · letI := ht
    exact Or.inr (alternating_imprimitive_cubic_index hX H hp)
  obtain ⟨k,hk,hsmall,hdiv,hidx⟩ := alternating_intransitive_index_cover (by omega) H ht
  specialize hidx hH
  by_cases h₃ : k ≤ 3
  · exact Or.inl ⟨k,hk,h₃,hidx⟩
  have hmono : (Nat.card X).choose 4 ≤ (Nat.card X).choose k := by
    have h₄ : 4 ≤ k := by omega
    have hm : k ≤ Nat.card X / 2 := by omega
    clear hidx hdiv hsmall hk h₃
    induction k, h₄ using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  rw [hidx]
  exact Or.inr ((choose_four_cubic_bound hX).trans_le (Nat.mul_le_mul_left _ hmono))

#print axioms Lemmata.SmallIndex.Proof.factorial_le_index_of_isPreprimitive
#print axioms alternating_primitive_index_factorial
#print axioms alternating_maximal_cubic_dichotomy

end HS.AlmostSimple
