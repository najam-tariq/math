module

public import Witness.FieldOuterExact
public import Witness.ClassicalTailLinearSmall

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable [Finite K] {G : Type} [Group G] [Finite G]

theorem field_degree {p d : ℕ} (hp : p.Prime) (hq : Nat.card K=p^d) : CharP K p := by
  letI := Fintype.ofFinite K
  obtain ⟨r,hr,f,hpr,hcard⟩ := FiniteField.card' K
  rw [←Nat.card_eq_fintype_card,hq] at hcard
  have hd : d≠0 := by
    intro hz
    have ht : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    rw [hq,hz,pow_zero] at ht
    omega
  have he := hp.dvd_of_dvd_pow (hcard ▸ dvd_pow_self p hd : p ∣ r^(f:ℕ))
  rw [(Nat.prime_dvd_prime_iff_eq hp hpr).mp he]
  exact hr

theorem table_apply {q p d : ℕ} (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    (hK : Nat.card K=q) (hn : 3≤n) (hp : p.Prime) (hq : q=p^d)
    (r : BucketRow) (hr : r.Checks) (hi : r.minIndex ≤ q^(n-1))
    (hs : r.size * Nat.gcd n (q-1) * (q-1) = BinaryMass.linearSize q n)
    (ho : 2*Nat.gcd n (q-1)*d=r.outer) : CosetIndexRepetition G := by
  subst q
  letI : CharP K p := field_degree hp hq
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero n := ⟨by omega⟩
  letI := socle_solvable N e hn hC
  have hdiv := quotient_card_dvd_outer N hC
  rw [Nat.card_congr (outerAutCongr e).toEquiv,outer_exact hn hq,ho] at hdiv
  refine r.checked_extension N hr ?_ (fun H hH => hi.trans ((projective_data e hn).1 H hH))
    hdiv (cosetIndexRepetition_of_solvable _)
  rw [Nat.card_congr e.toEquiv]
  have ht : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (Nat.card K-1) (by omega : 0<n))
  apply Nat.eq_of_mul_eq_mul_right (show 0<Nat.card K-1 by omega)
  exact psl_card.trans hs.symm

def tailParameters : List (ℕ × ℕ) :=
  [(3,5),(3,7),(3,8),(3,9),(3,11),(3,13),(3,16),(4,4),(4,5),(5,3),(5,4),(6,3)]

set_option maxHeartbeats 2000000 in
theorem small_socle (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    (ht : (n,Nat.card K)∈tailParameters) : CosetIndexRepetition G := by
  generalize hq : Nat.card K=q at ht
  simp only [tailParameters,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact table_apply (p:=5) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL3_5 tailL3_5_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=7) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL3_7 tailL3_7_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=2) (d:=3) N e hC hq (by decide) (by decide) (by decide)
      tailL3_8 tailL3_8_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=3) (d:=2) N e hC hq (by decide) (by decide) (by decide)
      tailL3_9 tailL3_9_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=11) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL3_11 tailL3_11_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=13) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL3_13 tailL3_13_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=2) (d:=4) N e hC hq (by decide) (by decide) (by decide)
      tailL3_16 tailL3_16_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=2) (d:=2) N e hC hq (by decide) (by decide) (by decide)
      tailL4_4 tailL4_4_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=5) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL4_5 tailL4_5_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=3) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL5_3 tailL5_3_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=2) (d:=2) N e hC hq (by decide) (by decide) (by decide)
      tailL5_4 tailL5_4_checked (by decide) (by decide +kernel) (by decide)
  · exact table_apply (p:=3) (d:=1) N e hC hq (by decide) (by decide) (by decide)
      tailL6_3 tailL6_3_checked (by decide) (by decide +kernel) (by decide)

#print axioms table_apply
#print axioms small_socle

end HS.AlmostSimple.FieldGeometry
