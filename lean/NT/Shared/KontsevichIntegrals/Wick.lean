import NT.Shared.KontsevichIntegrals.Moments
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.Pi

namespace KontsevichPotential

open MvPolynomial MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev Poly (ι : Type*) := MvPolynomial ι ℂ

def gaussianProduct (w : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (w i))

def monomialWeight (w : ι → ℝ≥0) (s : ι →₀ ℕ) : ℂ :=
  ∏ j, (moment (w j) (s j) : ℂ)

/-- The finite-dimensional Gaussian expectation on polynomials, expressed
as the linear map given by the products of actual one-dimensional moments. -/
def wick (w : ι → ℝ≥0) : Poly ι →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (monomialWeight w)

@[simp] theorem wick_monomial (w : ι → ℝ≥0) (s : ι →₀ ℕ) (c : ℂ) :
    wick w (monomial s c)=c*monomialWeight w s := by
  change Finsupp.linearCombination ℂ (monomialWeight w) (Finsupp.single s c)=_
  rw [Finsupp.linearCombination_single,smul_eq_mul]

@[simp] theorem wick_one (w : ι → ℝ≥0) : wick w 1=1 := by
  rw [← C_1,← monomial_zero',wick_monomial]
  simp [monomialWeight,moment_zero]

private theorem gaussian_pow_integrable (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal 0 v) := by
  exact integrable_pow_of_mem_interior_integrableExpSet
    (X := id) (μ := gaussianReal 0 v) (by simp) n

theorem gaussian_eval_integrable (w : ι → ℝ≥0) (p : Poly ι) :
    Integrable (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) p) (gaussianProduct w) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hp : Integrable (fun x : ι → ℝ => ∏ i, (x i : ℂ)^a i) (gaussianProduct w) := by
      exact Integrable.fintype_prod (μ := fun i => gaussianReal 0 (w i))
        (f := fun i (y : ℝ) => (y : ℂ)^a i) fun i => by
          have he : (fun y : ℝ => (y : ℂ)^a i) = fun y => ((y^a i : ℝ):ℂ) :=
            funext fun y => (Complex.ofReal_pow y _).symm
          change Integrable (fun y : ℝ => (y : ℂ)^a i) (gaussianReal 0 (w i))
          rw [he]
          exact (gaussian_pow_integrable (w i) (a i)).ofReal
    have he : (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) (monomial a c)) =
        fun x => c*(∏ i, (x i : ℂ)^a i) := by
      funext x
      rw [eval_monomial,Finsupp.prod_pow]
    rw [he]
    exact hp.const_mul c
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq

/-- The algebraic Wick functional agrees with actual integration against
the independent centered Gaussian coordinates. -/
theorem wick_eq_integral (w : ι → ℝ≥0) (p : Poly ι) :
    wick w p=∫ x : ι → ℝ, eval (fun i => (x i : ℂ)) p ∂gaussianProduct w := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [wick_monomial]
    simp_rw [eval_monomial,Finsupp.prod_pow]
    have hp : (∫ x : ι → ℝ, ∏ i, (x i : ℂ)^a i ∂gaussianProduct w)=monomialWeight w a := by
      calc
        _ = ∏ i, ∫ y : ℝ, (y : ℂ)^a i ∂gaussianReal 0 (w i) :=
          integral_fintype_prod_eq_prod (μ := fun i => gaussianReal 0 (w i))
            (fun i (y : ℝ) => (y : ℂ)^a i)
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          have he : (fun y : ℝ => (y : ℂ)^a i) = fun y => ((y^a i : ℝ):ℂ) :=
            funext fun y => (Complex.ofReal_pow y _).symm
          simp only [he,integral_complex_ofReal,moment]
    exact (congrArg (fun z => c*z) hp.symm).trans
      (integral_const_mul (μ := gaussianProduct w) c (fun x : ι → ℝ => ∏ i, (x i : ℂ)^a i)).symm
  | add p q hp hq =>
    rw [map_add,hp,hq]
    simp_rw [map_add]
    exact (integral_add (gaussian_eval_integrable w p) (gaussian_eval_integrable w q)).symm

private theorem moment_stein (v : ℝ≥0) (a : ℕ) :
    (moment v (a+1) : ℂ) = (v:ℝ)*(a:ℂ)*(moment v (a-1):ℂ) := by
  cases a with
  | zero => simp [moment_one]
  | succ a =>
    change (moment v (a+2):ℂ) = _
    rw [moment_succ_succ]
    push_cast
    ring

private theorem monomialWeight_stein (w : ι → ℝ≥0) (s : ι →₀ ℕ) (i : ι) :
    monomialWeight w (Finsupp.single i 1+s) =
      ((w i:ℝ):ℂ)*(s i:ℂ)*monomialWeight w (s-Finsupp.single i 1) := by
  classical
  unfold monomialWeight
  have h₁ := Finset.mul_prod_erase Finset.univ (fun j => (moment (w j) ((show ι →₀ ℕ from Finsupp.single i 1+s) j):ℂ))
    (Finset.mem_univ i)
  have h₂ := Finset.mul_prod_erase Finset.univ (fun j => (moment (w j) ((show ι →₀ ℕ from s-Finsupp.single i 1) j):ℂ))
    (Finset.mem_univ i)
  rw [← h₁,← h₂]
  have h : (∏ j ∈ Finset.univ.erase i, (moment (w j) ((show ι →₀ ℕ from Finsupp.single i 1+s) j):ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (moment (w j) ((show ι →₀ ℕ from s-Finsupp.single i 1) j):ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]
  rw [add_comm 1 (s i),moment_stein]
  ring

/-- Coordinatewise Gaussian integration by parts, derived algebraically
from the exact normal moments. -/
theorem wick_X_mul (w : ι → ℝ≥0) (i : ι) (p : Poly ι) :
    wick w (X i*p)=((w i:ℝ):ℂ)*wick w (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [MvPolynomial.X,monomial_mul,pderiv_monomial,one_mul,wick_monomial,wick_monomial,
      monomialWeight_stein]
    ring
  | add p q hp hq =>
    have hh : pderiv i (p+q)=pderiv i p+pderiv i q := map_add (pderiv i) _ _
    rw [mul_add,hh,map_add,map_add,hp,hq,mul_add]

/-- Trace-direction differentiation in the independent Gaussian coordinates. -/
def direction (w : ι → ℝ≥0) (t : ι → ℂ) : Poly ι →ₗ[ℂ] Poly ι :=
  ∑ i, (((w i:ℝ):ℂ)*t i) • (pderiv i).toLinearMap

def linearObservable (t : ι → ℂ) : Poly ι := ∑ i, C (t i)*X i

def variance (w : ι → ℝ≥0) (t : ι → ℂ) : ℂ :=
  ∑ i, ((w i:ℝ):ℂ)*t i^2

theorem direction_apply (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) :
    direction w t p=∑ i, C (((w i:ℝ):ℂ)*t i)*pderiv i p := by
  simp [direction,LinearMap.sum_apply,smul_eq_C_mul]

theorem direction_mul (w : ι → ℝ≥0) (t : ι → ℂ) (p q : Poly ι) :
    direction w t (p*q)=direction w t p*q+p*direction w t q := by
  simp_rw [direction_apply,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem direction_C (w : ι → ℝ≥0) (t : ι → ℂ) (c : ℂ) :
    direction w t (C c)=0 := by
  simp [direction_apply]

theorem direction_X (w : ι → ℝ≥0) (t : ι → ℂ) (i : ι) :
    direction w t (X i)=C (((w i:ℝ):ℂ)*t i) := by
  classical
  rw [direction_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne (Ne.symm hj)]
  · simp

theorem direction_linear (w : ι → ℝ≥0) (t : ι → ℂ) :
    direction w t (linearObservable t)=C (variance w t) := by
  unfold linearObservable variance
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [direction_mul,direction_C,direction_X,zero_mul,zero_add,← map_mul]
  congr 1
  ring

theorem wick_linear_mul (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) :
    wick w (linearObservable t*p)=wick w (direction w t p) := by
  simp only [linearObservable,direction_apply,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← smul_eq_C_mul,map_smul,wick_X_mul,← smul_eq_C_mul,map_smul]
  simp only [smul_eq_mul]
  ring

/-- The third centered mixed trace moment is the expectation of the third
directional derivative, in Wick-normal form. -/
theorem third_mixed_moment (w : ι → ℝ≥0) (t : ι → ℂ) (p : Poly ι) :
    wick w (linearObservable t^3*p) -
      3*variance w t*wick w (linearObservable t*p) =
        wick w (direction w t (direction w t (direction w t p))) := by
  let L := linearObservable t
  let D := direction w t
  let V := variance w t
  have h₁ (q : Poly ι) : wick w (L*q)=wick w (D q) := wick_linear_mul w t q
  have h₂ (q : Poly ι) : wick w (L*(L*q))=V*wick w q+wick w (D (D q)) := by
    rw [h₁,direction_mul,direction_linear,map_add,← smul_eq_C_mul,map_smul,h₁]
    rfl
  have he₁ : D (L*(L*p)) = C V*(L*p)+L*(C V*p)+L*(L*D p) := by
    simp only [D,L,V,direction_mul,direction_linear,mul_add,add_assoc]
  have he₂ (q : Poly ι) : wick w (C V*q)=V*wick w q := by
    rw [← smul_eq_C_mul,map_smul,smul_eq_mul]
  change wick w (L^3*p)-3*V*wick w (L*p)=wick w (D (D (D p)))
  rw [show L^3*p=L*(L*(L*p)) by ring,h₁,he₁,map_add,map_add,he₂,
    show L*(C V*p)=C V*(L*p) by ring,he₂,h₂,(h₁ p).symm]
  ring

end

#print axioms wick_eq_integral
#print axioms third_mixed_moment

end KontsevichPotential
