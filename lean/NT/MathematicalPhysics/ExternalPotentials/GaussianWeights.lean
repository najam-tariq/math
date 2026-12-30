import NT.MathematicalPhysics.ExternalPotentials.TraceDerivative
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped BigOperators Matrix NNReal

noncomputable section

theorem moment_odd (v : ℝ≥0) {a : ℕ} (h : Odd a) : moment v a=0 := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => exact moment_one v
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,moment_succ_succ,ih,mul_zero]

/-- Scaling the coordinates by q scales the variance by q² and each
moment by its exact degree. -/
theorem moment_coordinate_scale (v q : ℝ≥0) (a : ℕ) :
    moment (q^2*v) a=(q:ℝ)^a*moment v a := by
  induction a using Nat.twoStepInduction with
  | zero => simp [moment_zero]
  | one => simp [moment_one]
  | more a ha hb =>
    rw [moment_succ_succ,moment_succ_succ,ha,pow_add]
    push_cast
    ring

section Polynomial

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem even_finset_sum (s : Finset ι) {a : ι → ℕ}
    (h : ∀ i ∈ s, Even (a i)) : Even (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem monomialWeight_odd (w : ι → ℝ≥0) (a : ι →₀ ℕ)
    (h : Odd a.degree) : monomialWeight w a=0 := by
  classical
  have he : ∃ i, Odd (a i) := by
    by_contra! hn
    have he : Even a.degree := by
      rw [Finsupp.degree_eq_sum]
      exact even_finset_sum Finset.univ fun i _ => Nat.not_odd_iff_even.mp (hn i)
    exact (Nat.not_even_iff_odd.mpr h) he
  obtain ⟨i,hi⟩ := he
  unfold monomialWeight
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [moment_odd (w i) hi,Complex.ofReal_zero])

theorem wick_odd_homogeneous (w : ι → ℝ≥0) {p : Poly ι} {d : ℕ}
    (hp : p.IsHomogeneous d) (hd : Odd d) : wick w p=0 := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  have he : a.degree=d := by
    rw [Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support ha).symm
  rw [wick_monomial,monomialWeight_odd w a (he.symm ▸ hd),mul_zero]

private theorem weight_coordinate_scale (w : ι → ℝ≥0) (q : ℝ≥0) (a : ι →₀ ℕ) :
    monomialWeight (fun i => q^2*w i) a =
      (((q:ℝ):ℂ)^a.degree)*monomialWeight w a := by
  unfold monomialWeight
  simp_rw [moment_coordinate_scale,Complex.ofReal_mul,Complex.ofReal_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum]

theorem wick_homogeneous_coordinate_scale (w : ι → ℝ≥0) (q : ℝ≥0)
    {p : Poly ι} {d : ℕ} (hp : p.IsHomogeneous d) :
    wick (fun i => q^2*w i) p=(((q:ℝ):ℂ)^d)*wick w p := by
  conv_lhs => rw [p.as_sum,map_sum]
  conv_rhs => rw [p.as_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a.degree=d := by
    rw [Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support ha).symm
  rw [wick_monomial,wick_monomial,weight_coordinate_scale,he]
  ring

end Polynomial

theorem hermitianEntry_homogeneous {n : ℕ} (i j : Fin n) :
    (hermitianEntry i j).IsHomogeneous 1 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [hermitianEntry_upper h]
    exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)
  · subst j
    rw [hermitianEntry_diag]
    exact isHomogeneous_X ℂ _
  · rw [hermitianEntry_lower h]
    exact (isHomogeneous_X ℂ _).sub ((isHomogeneous_X ℂ _).C_mul _)

theorem matrixPower_entry_homogeneous {n : ℕ} (m : ℕ) (a b : Fin n) :
    (((hermitianPoly n)^m) a b).IsHomogeneous m := by
  induction m generalizing a b with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ ℂ 0
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply IsHomogeneous.sum
    intro j _
    exact (ih a j).mul (hermitianEntry_homogeneous j b)

theorem tracePower_homogeneous (n m : ℕ) : (tracePower n m).IsHomogeneous m := by
  unfold tracePower Matrix.trace
  exact IsHomogeneous.sum _ _ _ fun i _ => matrixPower_entry_homogeneous m i i

/-- Actual quintic-potential moments vanish for odd potential powers and
scale with exactly the declared external weight for even powers. -/
theorem quintic_odd_gaussian_moment (n : ℕ) (w : Coord n → ℝ≥0) {k : ℕ}
    (hk : Odd k) : wick w (tracePower n 5^k)=0 := by
  apply wick_odd_homogeneous w ((tracePower_homogeneous n 5).pow k)
  exact (show Odd 5 by decide).mul hk

theorem quintic_even_gaussian_scale (n k : ℕ) (w : Coord n → ℝ≥0) (q : ℝ≥0) :
    wick (fun i => q^2*w i) (tracePower n 5^(2*k))=
      (((q:ℝ):ℂ)^(10*k))*wick w (tracePower n 5^(2*k)) := by
  have he := wick_homogeneous_coordinate_scale w q ((tracePower_homogeneous n 5).pow (2*k))
  simpa only [← Nat.mul_assoc,show 5*2=10 by decide] using he

end

#print axioms quintic_odd_gaussian_moment
#print axioms quintic_even_gaussian_scale

end KontsevichExternal
