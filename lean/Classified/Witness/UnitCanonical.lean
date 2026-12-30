module

public import Witness.UnitProjective

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [Finite K] {q n : ℕ}

/-- The involution on any field of square cardinality, with no choice of generator. -/
abbrev quadraticStar (h : Nat.card K=q^2) : StarRing K where
  star x := x^q
  star_involutive := by
    intro x
    letI := Fintype.ofFinite K
    change (x^q)^q=x
    rw [←pow_mul,←pow_two,←h,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  star_mul x y := by rw [mul_pow,mul_comm]
  star_add x y := by
    letI := Fintype.ofFinite K
    obtain ⟨p,hp,j,hpr,hj⟩ := FiniteField.card' K
    letI : CharP K p := hp
    letI : Fact p.Prime := ⟨hpr⟩
    rw [←Nat.card_eq_fintype_card,h] at hj
    obtain ⟨f,_,hf⟩ := (Nat.dvd_prime_pow hpr).mp
      ((dvd_pow_self q (by decide : 2≠0)).trans (dvd_of_eq hj))
    change (x+y)^q=x^q+y^q
    rw [hf]
    exact map_add (iterateFrobenius K p f) x y

theorem projective_order (h : Nat.card K=q^2) (hn : 3≤n) :
    letI := quadraticStar h
    ((q:ℤ)+1)*(Nat.card (PSU K n) * (Nat.gcd (q+1) n : ℤ)) =
      ∏ i∈Finset.range n, (q:ℤ)^i*(q^(i+1)-(-1)^(i+1)) := by
  letI := quadraticStar h
  have hq : 2≤q := by
    have hh : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    rw [h] at hh
    by_contra! he
    interval_cases q <;> norm_num at hh
  exact projective_card (K:=K) ⟨hq,h,fun _ => rfl⟩ hn

#print axioms quadraticStar
#print axioms projective_order

end
end HS.AlmostSimple.Hermitian
