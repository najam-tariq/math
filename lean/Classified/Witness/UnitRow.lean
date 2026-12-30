module

public import Witness.UnitBinaryDegree
public import Witness.UnitPrimes
public import Witness.EvenSmall

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open BinaryGeometry Finset
structure Row where
  n : ℕ
  q : ℕ
  f : ℕ
  k : ℕ
  fs : List (ℕ × ℕ)

def minimum (n q : ℕ) := if q=2 then if n=6 then 96 else 2^(n-1) else q^exponent n

def Row.key (r : Row) := (r.n,r.q,r.f)
def Row.check (r : Row) (pool : List Lucas) (bound : ℕ → ℕ → ℕ) : Prop :=
  let s := factorValue r.fs
  let m := bound r.n r.q
  let t := weight r.n r.q r.f
  r.fs.all (fun pe => listed pool pe.1)=true ∧
  ((r.q:ℤ)+1)*((s:ℤ)*(Nat.gcd (r.q+1) r.n:ℤ)) =
    (∏ i∈range r.n, (r.q:ℤ)^i*(r.q^(i+1)-(-1)^(i+1))) ∧
  (if r.k=0 then
    ((fastSigma r.fs - (((range m).filter (fun i => i∣s)).image (fun i => s/i)).sum id : ℕ):ℚ) /
      s * quotientMassBound t < 1
  else
    2^r.k ≤ m ∧ ((fastSigma r.fs - prefixSum s r.k 0 : ℕ):ℚ) * quotientMassBound t < s)

instance (r : Row) (pool : List Lucas) (bound : ℕ → ℕ → ℕ) :
    Decidable (r.check pool bound) := by unfold Row.check; dsimp only; infer_instance

abbrev Row.Accepted (r : Row) := r.check certificates minimum

variable {X : Type} [Group X] [Finite X] {n q f : ℕ}

theorem Row.use_check [Finite K] (pool : List Lucas)
    (hpv : pool.all (fun a => a.test pool)=true) (bound : ℕ → ℕ → ℕ)
    (h : FieldSize K q) (hn : 3≤n)
    (ho : Nat.card X=Nat.card (PSU K n))
    (hi : ∀ H : Subgroup X, H≠⊤ → bound n q ≤ H.index)
    (r : Row) (ha : r.check pool bound) (hk : r.key=(n,q,f)) :
    kernelMass X * quotientMassBound (weight n q f) < 1 := by
  obtain ⟨j,l,g,k,fs⟩ := r
  simp only [Row.key,Prod.mk.injEq] at hk
  obtain ⟨rfl,rfl,rfl⟩ := hk
  obtain ⟨hp,he,ha⟩ := ha
  have hprime : ∀ pe∈fs, pe.1.Prime :=
    fun a h => listed_prime pool hpv _ (List.all_eq_true.mp hp a h)
  have hs : Nat.card X=factorValue fs := by
    have hm := projective_card h (by omega : 3≤j)
    rw [ho]
    have hg := Nat.gcd_pos_of_pos_left j (Nat.succ_pos l)
    have hv := mul_left_cancel₀ (by positivity : (l:ℤ)+1≠0) (hm.trans he.symm)
    exact_mod_cast mul_right_cancel₀ (by positivity : (Nat.gcd (l+1) j:ℤ)≠0) hv
  try dsimp only at ha
  split at ha
  · rw [weight,mul_assoc]
    refine Polar.excluded_mass fs ((range (bound j l)).filter (fun i => i∣factorValue fs))
      _ hprime hs (fun _ he => (mem_filter.mp he).2) ?_ ?_
    · exact fun H hH he => (hi H hH).not_gt (mem_range.mp (mem_filter.mp he).1)
    simpa only [weight,mul_assoc] using ha
  obtain ⟨hd,hc⟩ := ha
  have hpos := factorValue_pos hprime
  have hb := complement_le _ (2^k) k hpos le_rfl
  have hu := factorDivisors_sum_le fs
  rw [factorDivisors_correct hprime,sigma_eq hprime] at hu
  have hl : ((factorValue fs).divisors.filter (fun a => a*2^k ≤ factorValue fs)).sum id
      ≤ fastSigma fs - prefixSum (factorValue fs) k 0 := by omega
  have hm := BinarySp.mass_of_multiple (X:=X) (m:=2^k) hpos (dvd_of_eq hs)
    (fun H hH => hd.trans (hi H hH))
  apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hpos.le : (0:ℚ) ≤ factorValue fs)
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (hm.trans (Nat.cast_le.mpr hl)) (quotientMass_nonneg _)).trans_lt hc

theorem Row.apply [Finite K] (h : FieldSize K q) (hn : 6≤n)
    (ho : Nat.card X=Nat.card (PSU K n))
    (hi : ∀ H : Subgroup X, H≠⊤ → minimum n q ≤ H.index)
    (r : Row) (ha : r.Accepted) (hk : r.key=(n,q,f)) :
    kernelMass X * quotientMassBound (weight n q f) < 1 :=
  Row.use_check certificates certificates_valid minimum h (by omega) ho hi r ha hk

#print axioms Row.use_check
#print axioms Row.apply

end
end HS.AlmostSimple.Hermitian
