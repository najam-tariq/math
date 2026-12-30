module

public import Witness.FieldOuterBound

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable [Finite K]

theorem outer_le_bits (hn : 3≤n) (hs : 2^99 ≤ Nat.card K^(n-1)) :
    Nat.card (OuterAut (PSL(n,K))) ≤ bits (Nat.card K) n ^ 2 := by
  letI := Fintype.ofFinite K
  obtain ⟨p,hc,d,hp,hq⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := hc
  rw [← Nat.card_eq_fintype_card] at hq
  refine (outer_le_degree hn hq).trans ?_
  let m := (Nat.card K^(n-1)).log2
  have ht : Nat.card K^(n-1)≠0 := pow_ne_zero _ Nat.card_pos.ne'
  have hm : 99 ≤ m := (Nat.le_log2 ht).mpr hs
  have hf : (d:ℕ)*(n-1) ≤ m := by
    apply (Nat.le_log2 ht).mpr
    rw [hq,←pow_mul]
    exact Nat.pow_le_pow_left hp.two_le _
  change 2*n*(d:ℕ) ≤ (m+1)^2
  rw [Nat.mul_sub,Nat.mul_one] at hf
  have hd : (d:ℕ) ≤ m := by
    have h := Nat.mul_le_mul_left (d:ℕ) hn
    omega
  have hnd : (d:ℕ)*n ≤ 2*m := by omega
  nlinarith

theorem socle_solvable {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (e : N ≃* PSL(n,K)) (hn : 3≤n)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : Group.IsSolvable (G ⧸ N) := by
  letI := outer_solvable (K:=K) hn
  letI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
    (f:=(outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
  exact quotient_solvable_of_outer N hC

theorem large_socle {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* PSL(n,K)) (hn : 3≤n) (hq : 3≤Nat.card K)
    (hs : 2^99 ≤ Nat.card K^(n-1))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  letI := socle_solvable N e hn hC
  letI : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N→N)) DFunLike.coe_injective
  letI : Finite (OuterAut N) := inferInstanceAs (Finite ((MulAut N) ⧸ innerAut N))
  apply solvable_projective_extension N e hn hq hs
  refine (Nat.le_of_dvd Nat.card_pos (quotient_card_dvd_outer N hC)).trans ?_
  rw [Nat.card_congr (outerAutCongr e).toEquiv]
  exact outer_le_bits hn hs

#print axioms outer_le_bits
#print axioms socle_solvable
#print axioms large_socle

end HS.AlmostSimple.FieldGeometry
