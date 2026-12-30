module

public import Witness.QuadCut

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open FieldGeometry BinaryMass Finset Real
variable {n q r k D c : ℕ}

theorem radical (hq : 1<q) (hr : r∣linearSize q n) :
    (∏ p∈r.primeFactors,p)^2 ≤ q^charge n := by
  have hs : r.primeFactors ⊆ (peak q n).primeFactors := by
    intro p hh
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hh
    exact Nat.mem_primeFactors.mpr ⟨hp,peak_dvd hq hp (hp'.trans hr),(peak_pos hq n).ne'⟩
  have hdiv := (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  rw [charge,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_of_dvd (peak_pos hq n) hdiv).trans (peak_bound q n)) 2

theorem small_product (hp : Accept D k c) (hk : k≤10) (hq : 1<q)
    (hr : r∣linearSize q n) (hc : cutoff n≤q) (ht : Fits n (cutoff n) D c) :
    (∏ p∈r.primeFactors, BinaryMass.factor p) < √((2*q^(n-4):ℕ):ℝ) := by
  let R := ∏ p∈r.primeFactors,p
  have hnum : (2^c)^2 * R^2 < (2*q^(n-4))^D :=
    (Nat.mul_le_mul_left _ (radical hq hr)).trans_lt (ht.expand hq hc)
  have hnum' : ((2:ℝ)^c)^2*(R:ℝ)^2 < ((2*q^(n-4):ℕ):ℝ)^D := by exact_mod_cast hnum
  by_contra! h
  have he := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h D).trans (weighted_bound hp hk)
  have hz := pow_le_pow_left₀ (by positivity) he 2
  rw [←pow_mul,mul_comm D 2,pow_mul,Real.sq_sqrt (by positivity),mul_pow] at hz
  exact hnum'.not_ge hz

theorem mid_mass {X : Type} [Group X] [Finite X] (hn : 6≤n) (hu : n≤102)
    (hq : 1<q) (hc : cutoff n≤q) (ho : Nat.card X∣linearSize q n)
    (hi : ∀ H : Subgroup X, H≠⊤ → 2*q^(n-4) ≤ H.index) :
    kernelMass X<1 := by
  have he : (∏ p∈(Nat.card X).primeFactors, BinaryMass.factor p) < √((2*q^(n-4):ℕ):ℝ) := by
    rcases checks ⟨n,by omega⟩ hn with ht|ht|ht|ht
    · exact small_product price32 (by decide) hq ho hc ht
    · exact small_product Hermitian.price64 (by decide) hq ho hc ht
    · exact small_product price96 (by decide) hq ho hc ht
    exact small_product Hermitian.price128 (by decide) hq ho hc ht
  have hm := (kernel_bound _ hi).trans_lt he
  have hh : (kernelMass X:ℝ)<1 := lt_of_mul_lt_mul_right
    (by rw [one_mul]; exact hm) (Real.sqrt_nonneg ((2*q^(n-4):ℕ):ℝ))
  exact_mod_cast hh

#print axioms mid_mass

end
end HS.AlmostSimple.Quadratic
