import Mathlib

namespace AKLT

open scoped BigOperators

inductive SpinVar | uL | vL | uR | vR
  deriving DecidableEq

namespace Singlet

variable {R : Type*} [CommRing R]

private noncomputable def uL : MvPolynomial SpinVar R := MvPolynomial.X .uL
private noncomputable def vL : MvPolynomial SpinVar R := MvPolynomial.X .vL
private noncomputable def uR : MvPolynomial SpinVar R := MvPolynomial.X .uR
private noncomputable def vR : MvPolynomial SpinVar R := MvPolynomial.X .vR

noncomputable def determinant : MvPolynomial SpinVar R := uL*vR-vL*uR

noncomputable def basis (z a b : ℕ) : MvPolynomial SpinVar R :=
  uL^a*vL^(z-a)*uR^b*vR^(z-b)

noncomputable def representative (z k : ℕ) : MvPolynomial SpinVar R :=
  basis z (k-z) (min k z)

noncomputable def expansion (z : ℕ) (c : Fin (z+1) × Fin (z+1) → R) :
    MvPolynomial SpinVar R :=
  ∑ i, MvPolynomial.C (c i) * basis z i.1 i.2

/-- On the diagonal of a homogeneous binary form it suffices to use
the affine chart (X,1). Coefficients of X^k are the corresponding
homogeneous diagonal coefficients. -/
noncomputable def diagonal : MvPolynomial SpinVar R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun s => match s with
    | .uL | .uR => Polynomial.X
    | .vL | .vR => 1)

theorem diagonal_determinant : diagonal (determinant : MvPolynomial SpinVar R) = 0 := by
  simp [diagonal,determinant,uL,vL,uR,vR]

theorem diagonal_basis (z a b : ℕ) :
    diagonal (basis z a b : MvPolynomial SpinVar R)=Polynomial.X^(a+b) := by
  simp [diagonal,basis,uL,vL,uR,vR,pow_add]

theorem elementary_move {z a b : ℕ} (ha : a+1≤z) (hb : b<z) :
    (determinant : MvPolynomial SpinVar R) ∣ basis z (a+1) b - basis z a (b+1) := by
  exact ⟨uL^a*vL^(z-(a+1))*uR^b*vR^(z-(b+1)),by
    unfold determinant basis
    rw [show z-a=(z-(a+1))+1 by omega,show z-b=(z-(b+1))+1 by omega]
    simp only [pow_succ]
    ring⟩

theorem move_to_representative (z a b : ℕ) (ha : a≤z) (hb : b≤z) :
    (determinant : MvPolynomial SpinVar R) ∣ basis z a b-representative z (a+b) := by
  induction a generalizing b with
  | zero =>
    simp [representative,Nat.sub_eq_zero_of_le hb,min_eq_left hb]
  | succ a ih =>
    by_cases hz : b=z
    · subst b
      unfold representative
      rw [Nat.add_sub_cancel, min_eq_right (by omega : z≤a.succ+z)]
      simp
    · have hb' : b<z := lt_of_le_of_ne hb hz
      have h₁ := elementary_move (R:=R) ha hb'
      have h₂ := ih (b+1) (by omega) (by omega)
      have he : a.succ+b=a+(b+1) := by omega
      rw [he]
      convert dvd_add h₁ h₂ using 1
      ring

theorem diagonal_coeff (z : ℕ) (c : Fin (z+1) × Fin (z+1) → R) (k : ℕ) :
    (diagonal (expansion z c)).coeff k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (z+1) × Fin (z+1) => i.1.val+i.2.val=k), c i := by
  have hC (r : R) : diagonal (MvPolynomial.C r)=Polynomial.C r :=
    MvPolynomial.eval₂Hom_C _ _ _
  simp only [expansion,map_sum,map_mul,diagonal_basis,hC,
    Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    mul_ite,mul_one,mul_zero,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i.1.val+i.2.val=k)
  · simp only [h,if_true]
  · have h' : k≠i.1.val+i.2.val := Ne.symm h
    simp only [if_neg h,if_neg h']

/-- Exact diagonal kernel on the bidegree-(z,z) coefficient space.
The proof groups diagonal coefficients and uses explicit singlet
multiples for all moves inside a coefficient fiber. -/
theorem diagonal_kernel_iff (z : ℕ) (c : Fin (z+1) × Fin (z+1) → R) :
    diagonal (expansion z c)=0 ↔ determinant ∣ expansion z c := by
  constructor
  · intro h
    let D : Fin (z+1) × Fin (z+1) → ℕ := fun i => i.1.val+i.2.val
    let n := fun k => (representative z k : MvPolynomial SpinVar R)
    let A := fun i => MvPolynomial.C (c i) * basis z i.1 i.2
    let B := fun i => MvPolynomial.C (c i) * n (D i)
    have hBd : ∑ i, B i=0 := by
      have hmap : ∀ i ∈ (Finset.univ : Finset (Fin (z+1) × Fin (z+1))),
          D i ∈ Finset.range (2*z+1) := by
        intro i _
        exact Finset.mem_range.mpr (by dsimp [D]; have h₁:=i.1.isLt; have h₂:=i.2.isLt; omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmap B]
      apply Finset.sum_eq_zero
      intro k _
      have hzero := diagonal_coeff z c k
      rw [h,Polynomial.coeff_zero] at hzero
      change 0=∑ i ∈ Finset.univ.filter (fun i => D i=k), c i at hzero
      trans (∑ i ∈ Finset.univ.filter (fun i => D i=k), MvPolynomial.C (c i)*n k)
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        simp only [B,hi']
      · rw [← Finset.sum_mul,← map_sum,← hzero,map_zero,zero_mul]
    have hdiv : determinant ∣ ∑ i, (A i-B i) := by
      apply Finset.dvd_sum
      intro i _
      change determinant ∣ MvPolynomial.C (c i)*basis z i.1 i.2 - MvPolynomial.C (c i)*n (D i)
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (move_to_representative z i.1 i.2
        (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ i.2.isLt)) _
    rw [Finset.sum_sub_distrib,hBd,sub_zero] at hdiv
    exact hdiv
  · rintro ⟨q,hq⟩
    rw [hq,map_mul,diagonal_determinant,zero_mul]

/-- The fixed-degree diagonal spans all degree-2z binary forms:
every dehomogenized monomial up to degree 2z has a lift of bidegree (z,z). -/
theorem diagonal_representative (z k : ℕ) :
    diagonal (representative z k : MvPolynomial SpinVar R)=Polynomial.X^k := by
  rw [representative,diagonal_basis]
  congr 1
  omega

#print axioms diagonal_kernel_iff
#print axioms diagonal_representative

end Singlet

end AKLT
