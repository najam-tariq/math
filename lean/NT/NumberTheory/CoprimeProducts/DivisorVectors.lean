import NT.NumberTheory.CoprimeProducts.PrimeCoordinates

namespace McNewSetty

open Finset
open scoped BigOperators

noncomputable section

def Exponents (n : ℕ) := ∀ p : Primes n, Fin (height n p+1)

instance (n : ℕ) : Fintype (Exponents n) := by
  unfold Exponents
  infer_instance

instance (n : ℕ) : DecidableEq (Exponents n) := by
  unfold Exponents
  infer_instance

def zeroVector (n : ℕ) : Exponents n := fun _ => 0

def divisorVector {n : ℕ} [NeZero n] (d : ℕ) (hd : d∣n) : Exponents n :=
  fun p => ⟨d.factorization p.val,Nat.lt_succ_of_le (divisor_height_le hd p)⟩

def boundedFactors {n : ℕ} (e : Exponents n) : ℕ →₀ ℕ :=
  Finsupp.onFinset n.primeFactors (fun p => if hp : p ∈ n.primeFactors then (e ⟨p,hp⟩).val else 0)
    (by intro p hp; by_contra h; exact hp (dif_neg h))

theorem boundedFactors_le {n : ℕ} (e : Exponents n) : boundedFactors e≤n.factorization := by
  intro p
  rw [boundedFactors,Finsupp.onFinset_apply]
  split
  · rename_i h
    exact Nat.le_of_lt_succ (e ⟨p,h⟩).isLt
  · exact Nat.zero_le _

@[simp] theorem boundedFactors_at_prime {n : ℕ} (e : Exponents n) (p : Primes n) :
    boundedFactors e p.val=(e p).val := by
  rw [boundedFactors,Finsupp.onFinset_apply,dif_pos p.property]

theorem boundedFactors_divisorVector {n : ℕ} [NeZero n] {d : ℕ} (hd : d∣n) :
    boundedFactors (divisorVector d hd)=d.factorization := by
  ext p
  by_cases hp : p ∈ n.primeFactors
  · exact boundedFactors_at_prime _ ⟨p,hp⟩
  · have hn : n.factorization p=0 := Finsupp.notMem_support_iff.mp hp
    have h0 : d≠0 := fun h => NeZero.ne n (by simpa [h] using hd)
    have hh := (Nat.factorization_le_iff_dvd h0 (NeZero.ne n)).mpr hd p
    rw [boundedFactors,Finsupp.onFinset_apply,dif_neg hp]
    omega

abbrev Divisor (n : ℕ) := {d : ℕ // d ∈ n.divisors}

/-- Each divisor uses exactly one vector of coordinate exponents. -/
def divisorEquiv (n : ℕ) [NeZero n] : Divisor n ≃ Exponents n where
  toFun d := divisorVector d.val (Nat.dvd_of_mem_divisors d.property)
  invFun e := ⟨(boundedFactors e).prod (· ^ ·),
    Nat.mem_divisors.mpr ⟨Nat.prod_pow_dvd_of_le_factorization (boundedFactors_le e),NeZero.ne n⟩⟩
  left_inv d := by
    apply Subtype.ext
    change (boundedFactors (divisorVector d.val _)).prod (· ^ ·)=d.val
    rw [boundedFactors_divisorVector]
    exact Nat.prod_factorization_pow_eq_self
      (fun h0 => NeZero.ne n (by simpa [h0] using Nat.dvd_of_mem_divisors d.property))
  right_inv e := by
    funext p
    apply Fin.ext
    change (Nat.factorization ((boundedFactors e).prod (· ^ ·))) p.val=(e p).val
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (boundedFactors_le e),
      boundedFactors_at_prime]

theorem divisorEquiv_one (n : ℕ) [NeZero n] :
    divisorEquiv n ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne n)⟩=zeroVector n := by
  funext p
  apply Fin.ext
  simp [divisorEquiv,divisorVector,zeroVector]

/-- The zero exponent vector is precisely the excluded modulus one. -/
def activeExponentsEquiv (n : ℕ) [NeZero n] :
    ActiveDivisor n ≃ ↥((univ : Finset (Exponents n)).erase (zeroVector n)) where
  toFun d :=
    ⟨divisorVector d.val d.dvd, by
      simp only [mem_erase,mem_univ,and_true]
      intro h
      have h' : divisorEquiv n ⟨d.val,Nat.mem_divisors.mpr ⟨d.dvd,NeZero.ne n⟩⟩ =
          divisorEquiv n ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne n)⟩ := by
        rw [divisorEquiv_one]
        exact h
      exact (mem_activeDivisors_iff.mp d.property).1
        (congrArg Subtype.val ((divisorEquiv n).injective h'))⟩
  invFun e :=
    let d := (divisorEquiv n).symm e.val
    ⟨d.val,mem_activeDivisors_iff.mpr ⟨by
      intro hd
      have h : d=⟨1,Nat.one_mem_divisors.mpr (NeZero.ne n)⟩ := Subtype.ext hd
      have he := congrArg (divisorEquiv n) h
      rw [divisorEquiv_one] at he
      exact (mem_erase.mp e.property).1 (by simpa [d] using he),
      Nat.dvd_of_mem_divisors d.property,NeZero.ne n⟩⟩
  left_inv d := by
    apply Subtype.ext
    exact congrArg (fun e : Divisor n => e.val) ((divisorEquiv n).left_inv
      ⟨d.val,Nat.mem_divisors.mpr ⟨d.dvd,NeZero.ne n⟩⟩)
  right_inv e := by
    apply Subtype.ext
    exact (divisorEquiv n).right_inv e.val

theorem sum_active_exponents {M : Type*} [AddCommMonoid M]
    (n : ℕ) [NeZero n] (f : Exponents n → M) :
    (∑ d : ActiveDivisor n, f (divisorVector d.val d.dvd)) =
      ∑ e ∈ (univ : Finset (Exponents n)).erase (zeroVector n), f e := by
  calc
    _ = ∑ e : ↥((univ : Finset (Exponents n)).erase (zeroVector n)), f e.val :=
      (activeExponentsEquiv n).sum_comp (fun e => f e.val)
    _ = _ := Finset.sum_coe_sort _ _

#print axioms divisorEquiv
#print axioms sum_active_exponents

end
end McNewSetty
