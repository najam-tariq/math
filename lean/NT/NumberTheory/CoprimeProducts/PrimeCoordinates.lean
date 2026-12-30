import NT.NumberTheory.CoprimeProducts.Covering
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Fintype.EquivFin

namespace McNewSetty

open Finset
open scoped BigOperators

abbrev Primes (n : ℕ) := {p : ℕ // p ∈ n.primeFactors}

def height (n : ℕ) (p : Primes n) : ℕ := n.factorization p.val

abbrev primeMod (n : ℕ) (p : Primes n) : ℕ := p.val ^ height n p

theorem prime_at {n : ℕ} (p : Primes n) : Nat.Prime p.val :=
  Nat.prime_of_mem_primeFactors p.property

instance (n : ℕ) (p : Primes n) : NeZero (primeMod n p) :=
  ⟨pow_ne_zero _ (prime_at p).ne_zero⟩

theorem primeMod_dvd {n : ℕ} [NeZero n] (p : Primes n) : primeMod n p ∣ n :=
  (prime_at p).pow_dvd_iff_le_factorization (NeZero.ne n) |>.mpr le_rfl

def primeProjection {n : ℕ} [NeZero n] (p : Primes n) :
    ZMod n →+* ZMod (primeMod n p) :=
  ZMod.castHom (primeMod_dvd p) (ZMod (primeMod n p))

theorem project_eq_iff_dvd_sub_val {n d : ℕ} [NeZero n]
    (hd : d∣n) (x y : ZMod n) :
    ZMod.castHom hd (ZMod d) x=ZMod.castHom hd (ZMod d) y ↔ d∣(x-y).val := by
  rw [← sub_eq_zero,← map_sub,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]

/-- A divisor is determined by its prime powers, indexed by the primes
of the ambient modulus. The ambient prime set is enough even for d=1. -/
theorem divisor_dvd_of_prime_components {n d w : ℕ} [NeZero n] (hd : d∣n)
    (h : ∀ p : Primes n, p.val^(d.factorization p.val) ∣ w) : d ∣ w := by
  by_cases hw : w=0
  · simp [hw]
  have hd0 : d≠0 := fun h0 => NeZero.ne n (by simpa [h0] using hd)
  apply (Nat.factorization_le_iff_dvd hd0 hw).mp
  intro p
  by_cases hp : p ∈ n.primeFactors
  · exact (prime_at (n:=n) ⟨p,hp⟩).pow_dvd_iff_le_factorization hw |>.mp (h ⟨p,hp⟩)
  · have hn : n.factorization p=0 := by
      apply Finsupp.notMem_support_iff.mp
      exact hp
    have he := (Nat.factorization_le_iff_dvd hd0 (NeZero.ne n)).mpr hd p
    omega

def primeCoordinates {n : ℕ} [NeZero n] (x : ZMod n) : ∀ p : Primes n, ZMod (primeMod n p) :=
  fun p => primeProjection p x

theorem primeCoordinates_injective {n : ℕ} [NeZero n] :
    Function.Injective (primeCoordinates (n:=n)) := by
  intro x y h
  have hd := divisor_dvd_of_prime_components (n:=n) (d:=n) (w:=(x-y).val) dvd_rfl
    (fun p => (project_eq_iff_dvd_sub_val (primeMod_dvd p) x y).mp (congrFun h p))
  have he := (project_eq_iff_dvd_sub_val (d:=n) (n:=n) dvd_rfl x y).mpr hd
  simpa [ZMod.castHom_self] using he

theorem primeMod_product (n : ℕ) [NeZero n] : (∏ p : Primes n, primeMod n p)=n := by
  unfold primeMod height
  exact (Finset.prod_coe_sort n.primeFactors (fun q : ℕ => q ^ n.factorization q)).trans
    (Nat.prod_factorization_pow_eq_self (NeZero.ne n))

/-- The full prime-power coordinate map, with its CRT bijectivity proved
from factorization and cardinalities. -/
noncomputable def primeCoordinateEquiv (n : ℕ) [NeZero n] :
    ZMod n ≃ (∀ p : Primes n, ZMod (primeMod n p)) := by
  classical
  refine Equiv.ofBijective primeCoordinates ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨primeCoordinates_injective,?_⟩)
  rw [ZMod.card,Fintype.card_pi]
  simp_rw [ZMod.card]
  exact (primeMod_product n).symm

@[simp] theorem primeCoordinateEquiv_apply (n : ℕ) [NeZero n] (z : ZMod n) (p : Primes n) :
    primeCoordinateEquiv n z p=primeProjection p z := rfl

theorem divisor_height_le {n d : ℕ} [NeZero n] (hd : d ∣ n) (p : Primes n) :
    d.factorization p.val≤height n p := by
  have hd0 : d≠0 := fun h0 => NeZero.ne n (by simpa [h0] using hd)
  exact (Nat.factorization_le_iff_dvd hd0 (NeZero.ne n)).mpr hd p.val

/-- A class of any divisor modulus cuts the prime coordinates into the
corresponding lower-exponent fibers. -/
theorem projection_iff_prime_components {n d : ℕ} [NeZero n]
    (hd : d∣n) (x y : ZMod n) :
    ZMod.castHom hd (ZMod d) x=ZMod.castHom hd (ZMod d) y ↔
      ∀ p : Primes n,
        ZMod.castHom (pow_dvd_pow p.val (divisor_height_le hd p))
            (ZMod (p.val^(d.factorization p.val))) (primeProjection p x)=
          ZMod.castHom (pow_dvd_pow p.val (divisor_height_le hd p))
            (ZMod (p.val^(d.factorization p.val))) (primeProjection p y) := by
  have hd0 : d≠0 := fun h0 => NeZero.ne n (by simpa [h0] using hd)
  let low (p : Primes n) := ZMod.castHom (pow_dvd_pow p.val (divisor_height_le hd p))
      (ZMod (p.val^(d.factorization p.val)))
  have he (p : Primes n) :
      (low p).comp (primeProjection p) =
      ZMod.castHom ((pow_dvd_pow p.val (divisor_height_le hd p)).trans (primeMod_dvd p))
        (ZMod (p.val^(d.factorization p.val))) := RingHom.ext_zmod _ _
  rw [project_eq_iff_dvd_sub_val hd]
  constructor
  · intro h p
    change ((low p).comp (primeProjection p)) x =
      ((low p).comp (primeProjection p)) y
    rw [he,project_eq_iff_dvd_sub_val]
    exact ((prime_at p).pow_dvd_iff_le_factorization hd0).mpr le_rfl |>.trans h
  · intro h
    apply divisor_dvd_of_prime_components hd
    intro p
    have hp := h p
    change ((low p).comp (primeProjection p)) x =
      ((low p).comp (primeProjection p)) y at hp
    rwa [he,project_eq_iff_dvd_sub_val] at hp

#print axioms primeCoordinateEquiv
#print axioms projection_iff_prime_components

end McNewSetty
