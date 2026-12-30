module

public import Witness.ProjectiveMassCap
public import Witness.ProjectiveEnvelope

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open BinaryMass BinaryGeometry

structure Row where
  dim : ℕ
  q : ℕ
  degree : ℕ
  depth : ℕ
  factors : List (ℕ × ℕ)

def outerSize (n q f : ℕ) := 2*Nat.gcd n (q-1)*f

def Row.key (r : Row) := (r.dim,r.q,r.degree)

def Row.Accepted (r : Row) : Prop :=
  let a := factorValue r.factors
  let t := outerSize r.dim r.q r.degree
  (r.factors.all (fun pe => fastPrime pe.1) = true) ∧
  a * Nat.gcd r.dim (r.q-1) * (r.q-1) = linearSize r.q r.dim ∧
  2^r.depth ≤ r.q^(r.dim-1) ∧
  ((fastSigma r.factors - prefixSum a r.depth 0 : ℕ) : ℚ) * quotientMassBound t < a

instance (r : Row) : Decidable r.Accepted := by unfold Row.Accepted; dsimp only; infer_instance

variable [Finite K] {G : Type} [Group G] [Finite G] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem Row.apply (r : Row) (h : r.Accepted)
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K)) (hn : 3≤n)
    (hq : Nat.card K=p^f) (hf : 0<f) (hkey : r.key=(n,Nat.card K,f))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  obtain ⟨d,q,j,k,fs⟩ := r
  simp only [Row.key,Prod.mk.injEq] at hkey
  obtain ⟨hd,hq',hj⟩ := hkey
  subst d q j
  letI : NeZero n := ⟨by omega⟩
  letI := socle_solvable N e hn hC
  have hd := quotient_card_dvd_outer N hC
  rw [Nat.card_congr (outerAutCongr e).toEquiv,outer_exact hn hq] at hd
  have ht : 0 < outerSize n (Nat.card K) f :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ (by omega))) hf
  have hw : 0 ≤ quotientMassBound (outerSize n (Nat.card K) f) := quotientMass_nonneg _
  obtain ⟨hp,ho,hk,hs⟩ := h
  have hprime : ∀ pe∈fs, pe.1.Prime := fun pe he => fastPrime_sound _ (List.all_eq_true.mp hp pe he)
  have hcard : Nat.card N = factorValue fs := by
    rw [Nat.card_congr e.toEquiv]
    have h1 : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (Nat.card K-1) (by omega : 0<n))
    apply Nat.eq_of_mul_eq_mul_right (show 0<Nat.card K-1 by omega)
    exact psl_card.trans ho.symm
  have hpos := factorValue_pos hprime
  have hb := complement_le _ (Nat.card K^(n-1)) k hpos hk
  have hu := factorDivisors_sum_le fs
  rw [factorDivisors_correct hprime,sigma_eq hprime] at hu
  have hl : ((factorValue fs).divisors.filter (fun a => a*Nat.card K^(n-1) ≤ factorValue fs)).sum id
      ≤ fastSigma fs - prefixSum (factorValue fs) k 0 := by omega
  have hm := kernelMass_le_divisor_tail (X:=N) _ (projective_data e hn).1
  rw [hcard,←Nat.cast_sum] at hm
  apply normal_extension N ht.ne' hd (cosetIndexRepetition_of_solvable _)
  refine (mul_le_mul_of_nonneg_right hm hw).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_one (by exact_mod_cast hpos)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hw).trans_lt hs

#print axioms Row.apply

end HS.AlmostSimple.FieldGeometry
