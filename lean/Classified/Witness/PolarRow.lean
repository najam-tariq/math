module

public import Witness.PolarOrder
public import Witness.SymplecticMass
public import Witness.ProjectiveMassCap

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open BinaryGeometry

structure Row where
  dim : ℕ
  p : ℕ
  f : ℕ
  depth : ℕ
  factors : List (ℕ × ℕ)

def Row.key (r : Row) := (r.dim,r.p,r.f)

def Row.Accepted (r : Row) : Prop :=
  let a := factorValue r.factors
  let q := r.p^r.f
  (r.factors.all (fun pe => fastPrime pe.1) = true) ∧
  a = size q r.dim ∧ 2^r.depth ≤ q^(2*r.dim-2)*r.p ∧
  ((fastSigma r.factors - prefixSum a r.depth 0 : ℕ) : ℚ) * quotientMassBound (2*r.f) < a

instance (r : Row) : Decidable r.Accepted := by unfold Row.Accepted; dsimp only; infer_instance

variable {X : Type} [Group X] [Finite X] {p f d q : ℕ}

def IndexBound (X : Type) [Group X] (d q p : ℕ) :=
  ∀ H : Subgroup X, H≠⊤ → q^(2*d-2)*p ≤ H.index

theorem Row.apply_depth (r : Row) (h : r.Accepted)
    (hd : Nat.card X ∣ size q d) (hi : ∀ H : Subgroup X, H≠⊤ → 2^r.depth ≤ H.index)
    (hq : q=p^f) (hkey : r.key=(d,p,f)) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  obtain ⟨m,l,j,k,fs⟩ := r
  simp only [Row.key,Prod.mk.injEq] at hkey
  obtain ⟨hm,hl,hj⟩ := hkey
  subst m l j q
  obtain ⟨hp,ho,hk,hs⟩ := h
  have hprime : ∀ pe∈fs, pe.1.Prime := fun pe he => fastPrime_sound _ (List.all_eq_true.mp hp pe he)
  have hpos := factorValue_pos hprime
  have hb := complement_le _ (2^k) k hpos le_rfl
  have hu := factorDivisors_sum_le fs
  rw [factorDivisors_correct hprime,sigma_eq hprime] at hu
  have hl : ((factorValue fs).divisors.filter (fun a => a*2^k ≤ factorValue fs)).sum id
      ≤ fastSigma fs - prefixSum (factorValue fs) k 0 := by omega
  have hm := BinarySp.mass_of_multiple (X:=X) (m:=2^k) hpos (hd.trans (dvd_of_eq ho.symm))
    (fun H hH => hi H hH)
  apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hpos.le : (0:ℚ) ≤ factorValue fs)
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (hm.trans (Nat.cast_le.mpr hl)) (quotientMass_nonneg _)).trans_lt hs

theorem Row.apply (r : Row) (h : r.Accepted)
    (hd : Nat.card X ∣ size q d) (hi : IndexBound X d q p)
    (hq : q=p^f) (hkey : r.key=(d,p,f)) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  apply r.apply_depth h hd _ hq hkey
  have hl : 2^r.depth ≤ (r.p^r.f)^(2*r.dim-2)*r.p := h.2.2.1
  simp only [Row.key,Prod.mk.injEq] at hkey
  rw [hkey.1,hkey.2.1,hkey.2.2,←hq] at hl
  exact fun H hH => hl.trans (hi H hH)

#print axioms Row.apply

end
end HS.AlmostSimple.Polar
