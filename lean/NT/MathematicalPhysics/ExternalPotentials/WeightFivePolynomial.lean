import NT.MathematicalPhysics.ExternalPotentials.ExternalCoefficient
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace KontsevichExternal

open MvPolynomial
open scoped BigOperators

noncomputable section

/-- The three trace variables p₁, p₃, p₅ contributing to weight five. -/
def oddWeights (i : Fin 3) : ℕ := 2*i.val+1

def p1Five : Fin 3 →₀ ℕ := Finsupp.single 0 5
def p1TwoP3 : Fin 3 →₀ ℕ := Finsupp.single 0 2+Finsupp.single 1 1
def p5Once : Fin 3 →₀ ℕ := Finsupp.single 2 1

def oddWeightFivePoly (a b c : ℂ) : MvPolynomial (Fin 3) ℂ :=
  monomial p1Five a+monomial p1TwoP3 b+monomial p5Once c

private theorem oddWeightFive_solutions (a b c : ℕ) (h : a+b*3+c*5=5) :
    (a=5 ∧ b=0 ∧ c=0) ∨ (a=2 ∧ b=1 ∧ c=0) ∨
      (a=0 ∧ b=0 ∧ c=1) := by
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> omega

private theorem oddWeightFive_exponents {s : Fin 3 →₀ ℕ}
    (h : Finsupp.weight oddWeights s=5) : s=p1Five ∨ s=p1TwoP3 ∨ s=p5Once := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype s (fun i (v : ℕ) => v • oddWeights i) (fun _ => zero_smul _ _),
    Fin.sum_univ_three] at h
  simp only [oddWeights,nsmul_eq_mul] at h
  have h' : s 0+s 1*3+s 2*5=5 := by simpa using h
  have he := oddWeightFive_solutions (s 0) (s 1) (s 2) h'
  rcases he with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · left
    apply Finsupp.ext
    intro i
    fin_cases i
    · change s 0=p1Five 0
      rw [h₀]
      norm_num [p1Five, Finsupp.single_apply]
    · change s 1=p1Five 1
      rw [h₁]
      norm_num [p1Five, Finsupp.single_apply]
    · change s 2=p1Five 2
      rw [h₂]
      norm_num [p1Five, Finsupp.single_apply]
      decide
  · right; left
    apply Finsupp.ext
    intro i
    fin_cases i
    · change s 0=p1TwoP3 0
      rw [h₀]
      norm_num [p1TwoP3, Finsupp.single_apply]
    · change s 1=p1TwoP3 1
      rw [h₁]
      norm_num [p1TwoP3, Finsupp.single_apply]
    · change s 2=p1TwoP3 2
      rw [h₂]
      norm_num [p1TwoP3, Finsupp.single_apply]
      decide
  · right; right
    apply Finsupp.ext
    intro i
    fin_cases i
    · change s 0=p5Once 0
      rw [h₀]
      norm_num [p5Once, Finsupp.single_apply] <;> decide
    · change s 1=p5Once 1
      rw [h₁]
      norm_num [p5Once, Finsupp.single_apply] <;> decide
    · change s 2=p5Once 2
      rw [h₂]
      norm_num [p5Once, Finsupp.single_apply]

theorem p1Five_ne_p1TwoP3 : p1Five ≠ p1TwoP3 := by
  intro h
  have he := congrArg (fun s : Fin 3 →₀ ℕ => s 0) h
  norm_num [p1Five,p1TwoP3] at he

theorem p1Five_ne_p5Once : p1Five ≠ p5Once := by
  intro h
  have he := congrArg (fun s : Fin 3 →₀ ℕ => s 0) h
  norm_num [p1Five,p5Once,Finsupp.single_eq_of_ne (show (0:Fin 3) ≠ 2 by decide)] at he

theorem p1TwoP3_ne_p5Once : p1TwoP3 ≠ p5Once := by
  intro h
  have he := congrArg (fun s : Fin 3 →₀ ℕ => s 0) h
  norm_num [p1TwoP3,p5Once,Finsupp.single_eq_of_ne (show (0:Fin 3) ≠ 2 by decide)] at he

/-- At external weight five there are exactly the three available monomials
from the odd trace variables. -/
theorem oddWeightFive_shape {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsWeightedHomogeneous oddWeights 5) :
    P=oddWeightFivePoly (P.coeff p1Five) (P.coeff p1TwoP3) (P.coeff p5Once) := by
  ext s
  by_cases hs : s=p1Five
  · subst s
    simp [oddWeightFivePoly,Ne.symm p1Five_ne_p1TwoP3,Ne.symm p1Five_ne_p5Once]
  · by_cases ht : s=p1TwoP3
    · subst s
      simp [oddWeightFivePoly,p1Five_ne_p1TwoP3,Ne.symm p1TwoP3_ne_p5Once]
    · by_cases hu : s=p5Once
      · subst s
        simp [oddWeightFivePoly,p1Five_ne_p5Once,p1TwoP3_ne_p5Once]
      · have hz : P.coeff s=0 := by
          by_contra hn
          rcases oddWeightFive_exponents (hP hn) with h | h | h
          · exact hs h
          · exact ht h
          · exact hu h
        simp [hz,oddWeightFivePoly,Ne.symm hs,Ne.symm ht,Ne.symm hu]

theorem oddWeightFive_eval_common (a b c z : ℂ) :
    eval (fun _ => z) (oddWeightFivePoly a b c) = a*z^5+b*z^3+c*z := by
  simp only [oddWeightFivePoly,map_add,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_three]
  simp [p1Five,p1TwoP3,p5Once,pow_succ]

/-- Convert odd traces p₁,p₃,p₅ to the printed independent external times. -/
def externalSub : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![-X 0, C (-3:ℂ)*X 1, C (-5:ℂ)*X 2]

theorem signed_external_weight_five (u : ℂ) :
    aeval externalSub (C (-u^2/800)*oddWeightFivePoly 180 600 165) =
      C (u^2/800)*(C 180*X (0:Fin 3)^5+
        C 1800*X (0:Fin 3)^2*X (1:Fin 3)+C 825*X (2:Fin 3)) := by
  have he0 : C (180:ℂ)*X (0:Fin 3)^5 = monomial p1Five (180:ℂ) :=
    C_mul_X_pow_eq_monomial
  have he1 : C (600:ℂ)*X (0:Fin 3)^2*X (1:Fin 3) =
      monomial p1TwoP3 (600:ℂ) := by
    rw [C_mul_X_pow_eq_monomial,X,monomial_mul,mul_one]
    rfl
  have he2 : C (165:ℂ)*X (2:Fin 3) = monomial p5Once (165:ℂ) :=
    C_mul_X_eq_monomial
  rw [oddWeightFivePoly,← he0,← he1,← he2]
  simp only [map_mul,map_add,map_pow,aeval_C,aeval_X,algebraMap_eq]
  have ha : externalSub 0= -X 0 := rfl
  have hb : externalSub 1=C (-3:ℂ)*X 1 := rfl
  have hc : externalSub 2=C (-5:ℂ)*X 2 := rfl
  rw [ha,hb,hc]
  rw [show C (-u^2/800) = -(C (u^2/800) : MvPolynomial (Fin 3) ℂ) by rw [neg_div,map_neg]]
  rw [show C (1800:ℂ)=C (600:ℂ)*C (3:ℂ) by rw [← C_mul]; norm_num,
    show C (825:ℂ)=C (165:ℂ)*C (5:ℂ) by rw [← C_mul]; norm_num,
    show C (-3:ℂ) = -(C (3:ℂ) : MvPolynomial (Fin 3) ℂ) by rw [map_neg],
    show C (-5:ℂ) = -(C (5:ℂ) : MvPolynomial (Fin 3) ℂ) by rw [map_neg]]
  ring

end

#print axioms oddWeightFive_shape
#print axioms signed_external_weight_five

end KontsevichExternal
