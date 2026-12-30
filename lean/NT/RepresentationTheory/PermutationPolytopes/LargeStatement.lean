import NT.RepresentationTheory.PermutationPolytopes.PrimeBlockAction
import NT.RepresentationTheory.PermutationPolytopes.PrimeRatio

namespace PermutationPolytope

open Finset
open scoped BigOperators Matrix

noncomputable section

local instance {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, NeZero (p i)] : Fintype (Multiplicative (PrimeDual p)) :=
  inferInstanceAs (Fintype (PrimeDual p))

def examplePrime (i : Fin 5) : ℕ := (![2,3,5,7,11] : Fin 5 → ℕ) i

theorem examplePrime_isPrime : ∀ i, Nat.Prime (examplePrime i) := by decide
theorem examplePrime_injective : Function.Injective examplePrime := by decide

instance (i : Fin 5) : NeZero (examplePrime i) := ⟨(examplePrime_isPrime i).ne_zero⟩

abbrev LargeAction := PrimeAction examplePrime

theorem largeAction_degree : Fintype.card LargeAction=73920 := by
  rw [primeAction_degree_eq_product _ examplePrime_isPrime]
  decide

theorem largeAction_dimension :
    representationPolytopeDim (G:=PrimeDual examplePrime) (Y:=LargeAction)=36854 := by
  have h := primeAction_dimension_add_one examplePrime
  rw [show (∏ i, (2*examplePrime i-1))=36855 by decide] at h
  omega

theorem largeStable_degree_lower {Y : Type*} [Fintype Y] [DecidableEq Y]
    [AddAction (PrimeDual examplePrime) Y]
    (h : StablyEquivalent (actionRepresentation (G:=PrimeDual examplePrime) (Y:=LargeAction) ℝ)
      (actionRepresentation (G:=PrimeDual examplePrime) (Y:=Y) ℝ)) :
    73920≤Fintype.card Y := by
  calc
    73920 = Fintype.card LargeAction := largeAction_degree.symm
    _ = Fintype.card (Fin 5 → Bool) * (∏ i, examplePrime i) :=
      primeAction_degree examplePrime examplePrime_isPrime
    _ ≤ Fintype.card Y := primeStable_degree_lower examplePrime examplePrime_isPrime
      examplePrime_injective (Y:=Y) h

def LargeInstanceOfConjecture52 : Prop :=
  ∃ (k : ℕ) (A : AddAction (PrimeDual examplePrime) (Fin k)),
    letI := A
    k≤2*representationPolytopeDim (G:=PrimeDual examplePrime) (Y:=LargeAction) ∧
      StablyEquivalent (actionRepresentation (G:=PrimeDual examplePrime) (Y:=LargeAction) ℝ)
        (actionRepresentation (G:=PrimeDual examplePrime) (Y:=Fin k) ℝ)

theorem largeInstanceOfConjecture52_false : ¬ LargeInstanceOfConjecture52 := by
  rintro ⟨k,A,hk,hA⟩
  letI := A
  have hl := largeStable_degree_lower hA
  rw [largeAction_dimension] at hk
  rw [Fintype.card_fin] at hl
  omega

def primeOfSet (s : Finset Nat.Primes) (i : s) : ℕ := i.val.val

theorem primeOfSet_isPrime (s : Finset Nat.Primes) (i : s) : (primeOfSet s i).Prime :=
  i.val.property

theorem primeOfSet_injective (s : Finset Nat.Primes) : Function.Injective (primeOfSet s) :=
  Subtype.val_injective.comp Subtype.val_injective

instance (s : Finset Nat.Primes) (i : s) : NeZero (primeOfSet s i) :=
  ⟨(primeOfSet_isPrime s i).ne_zero⟩

/-- No universal multiple of the affine dimension bounds the degree of a
stably equivalent permutation representation of the same group. -/
theorem stable_degree_ratio_unbounded (C : ℝ) :
    ∃ s : Finset Nat.Primes, s.Nonempty ∧
      ∀ (k : ℕ) (A : AddAction (PrimeDual (primeOfSet s)) (Fin k)),
        letI := A
        StablyEquivalent
          (actionRepresentation (G:=PrimeDual (primeOfSet s)) (Y:=PrimeAction (primeOfSet s)) ℝ)
          (actionRepresentation (G:=PrimeDual (primeOfSet s)) (Y:=Fin k) ℝ) →
          C*(representationPolytopeDim (G:=PrimeDual (primeOfSet s))
            (Y:=PrimeAction (primeOfSet s)) : ℝ) < (k:ℝ) := by
  classical
  obtain ⟨s,hs,hp⟩ := prime_product_ratio_unbounded (max C 0)
  refine ⟨s,hs,?_⟩
  intro k A h
  letI := A
  letI : Nonempty (↥s) := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  have hdim := primeAction_dimension_add_one (primeOfSet s)
  have ht := primeStable_degree_lower (primeOfSet s) (primeOfSet_isPrime s)
    (primeOfSet_injective s) h
  have ht' : (∏ i : s, 2*primeOfSet s i) ≤ Fintype.card (Fin k) := by
    rw [← primeAction_degree_eq_product (primeOfSet s) (primeOfSet_isPrime s),
      primeAction_degree (primeOfSet s) (primeOfSet_isPrime s)]
    exact ht
  rw [Fintype.card_fin] at ht'
  have hcast1 : ((∏ i : s, (2*primeOfSet s i-1) : ℕ):ℝ) =
      ∏ p ∈ s, (2*(p:ℝ)-1) := by
    rw [Nat.cast_prod,← Finset.prod_coe_sort s (fun p : Nat.Primes => 2*(p:ℝ)-1)]
    apply Finset.prod_congr rfl
    intro i _
    have hi := (primeOfSet_isPrime s i).two_le
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    simp [primeOfSet]
  have hcast2 : ((∏ i : s, 2*primeOfSet s i : ℕ):ℝ) =
      ∏ p ∈ s, 2*(p:ℝ) := by
    rw [Nat.cast_prod,← Finset.prod_coe_sort s (fun p : Nat.Primes => 2*(p:ℝ))]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_mul]
    rfl
  have hd : (representationPolytopeDim (G:=PrimeDual (primeOfSet s))
      (Y:=PrimeAction (primeOfSet s)) : ℝ) ≤ ∏ p ∈ s, (2*(p:ℝ)-1) := by
    rw [← hcast1]
    exact_mod_cast (show representationPolytopeDim (G:=PrimeDual (primeOfSet s))
      (Y:=PrimeAction (primeOfSet s)) ≤ ∏ i : s, (2*primeOfSet s i-1) by omega)
  have hk : (∏ p ∈ s, 2*(p:ℝ)) ≤ k := by
    rw [← hcast2]
    exact_mod_cast ht'
  exact ((mul_le_mul_of_nonneg_right (le_max_left C (0:ℝ)) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hd (le_max_right C (0:ℝ)))).trans_lt (hp.trans_le hk)

#print axioms largeAction_dimension
#print axioms largeInstanceOfConjecture52_false
#print axioms stable_degree_ratio_unbounded

end
end PermutationPolytope
