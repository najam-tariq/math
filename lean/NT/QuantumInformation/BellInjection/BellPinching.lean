import NT.QuantumInformation.BellInjection.BellBasis

open Finset Matrix
open scoped BigOperators Classical
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

/-- Add a maximally mixed reservoir hub C to a block on the input
hub A. The input block can be off-diagonal in the reference system. -/
def appendMixedHub (A : Matrix (Site d) (Site d) ℂ) : Matrix (Hubs d) (Hubs d) ℂ :=
  fun x y => if x.2=y.2 then A x.1 y.1/(d:ℂ) else 0

def matrixElement {X : Type*} [Fintype X] (a b : X→ℂ) (M : Matrix X X ℂ) : ℂ :=
  ∑ x, star (a x)*(∑ y,M x y*b y)

theorem outer_sandwich {X : Type*} [Fintype X] (v w : X→ℂ) (M : Matrix X X ℂ) :
    outer v v*M*outer w w = matrixElement v w M • outer v w := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,matrixElement,outer,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma appendMixedHub_bell_row (A : Matrix (Site d) (Site d) ℂ) (u : BellLabel d)
    (a c : Site d) (hc : c=a+u.2) :
    (∑ y : Hubs d, appendMixedHub d A (a,c) y*bellCoeff d u y) =
      (A a a/(d:ℂ))*phase d (a*u.1) := by
  rw [Fintype.sum_prod_type]
  have he (b z : Site d) : appendMixedHub d A (a,c) (b,z)*bellCoeff d u (b,z) =
      if z=c then (A a b/(d:ℂ))*bellCoeff d u (b,c) else 0 := by
    by_cases h : z=c
    · subst z
      simp [appendMixedHub]
    · have hn : c≠z := fun hh => h hh.symm
      simp [appendMixedHub,h,hn]
  simp_rw [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hb (b : Site d) : c=b+u.2 ↔ b=a := by
    constructor
    · intro hh
      exact (add_right_cancel (hc.symm.trans hh)).symm
    · rintro rfl
      exact hc
  simp only [bellCoeff,hb,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Each unnormalized Bell vector sees the same trace of the input
block from A, including off-diagonal blocks indexed by a reference. -/
theorem bell_compression (A : Matrix (Site d) (Site d) ℂ) (u : BellLabel d) :
    matrixElement (bellCoeff d u) (bellCoeff d u) (appendMixedHub d A) =
      Matrix.trace A/(d:ℂ) := by
  unfold matrixElement
  rw [Fintype.sum_prod_type]
  have h (a c : Site d) :
      star (bellCoeff d u (a,c))*
        (∑ y : Hubs d, appendMixedHub d A (a,c) y*bellCoeff d u y) =
          if c=a+u.2 then A a a/(d:ℂ) else 0 := by
    by_cases hc : c=a+u.2
    · rw [if_pos hc,appendMixedHub_bell_row d A u a c hc]
      simp only [bellCoeff,hc,if_true]
      rw [mul_left_comm,phase_unit,mul_one]
    · simp [bellCoeff,hc]
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.sum_div,Matrix.trace,Matrix.diag_apply]

lemma bellProjector_appendMixedHub (A : Matrix (Site d) (Site d) ℂ) (u : BellLabel d) :
    bellProjector d u*appendMixedHub d A*bellProjector d u =
      (Matrix.trace A/(d:ℂ)^2) • bellProjector d u := by
  unfold bellProjector
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,outer_sandwich,bell_compression]
  simp only [smul_smul]
  exact congrArg (fun x : ℂ => x • outer (bellCoeff d u) (bellCoeff d u)) (by
    simp only [div_eq_mul_inv]
    ring)

def bellPinch (M : Matrix (Hubs d) (Hubs d) ℂ) : Matrix (Hubs d) (Hubs d) ℂ :=
  ∑ u : BellLabel d, bellProjector d u*M*bellProjector d u

theorem bellPinch_appendMixedHub (A : Matrix (Site d) (Site d) ℂ) :
    bellPinch d (appendMixedHub d A)=(Matrix.trace A/(d:ℂ)^2) •
      (1 : Matrix (Hubs d) (Hubs d) ℂ) := by
  unfold bellPinch
  simp_rw [bellProjector_appendMixedHub]
  rw [← Finset.smul_sum,bellProjector_sum]

def referenceSlice {R : Type*} (ρ : Matrix (R×Site d) (R×Site d) ℂ) (r s : R) :
    Matrix (Site d) (Site d) ℂ := fun a b => ρ (r,a) (s,b)

def referenceMarginal {R : Type*} (ρ : Matrix (R×Site d) (R×Site d) ℂ) :
    Matrix R R ℂ := fun r s => Matrix.trace (referenceSlice d ρ r s)

/-- The pinching acts only on the physical hubs; the reference is
kept, including all of its coherences. -/
def referenceBellPinch {R : Type*} (ρ : Matrix (R×Site d) (R×Site d) ℂ) :
    Matrix (R×Hubs d) (R×Hubs d) ℂ :=
  fun x y => bellPinch d (appendMixedHub d (referenceSlice d ρ x.1 y.1)) x.2 y.2

/-- For arbitrary input on reference and input site, the mixed
reservoir hub and Bell pinching leave exactly the reference marginal
tensored with the maximally mixed two-hub state. -/
theorem bell_pinching_with_reference {R : Type*} (ρ : Matrix (R×Site d) (R×Site d) ℂ) :
    referenceBellPinch d ρ =
      (fun x y => if x.2=y.2 then referenceMarginal d ρ x.1 y.1/(d:ℂ)^2 else 0) := by
  ext x y
  unfold referenceBellPinch referenceMarginal
  rw [bellPinch_appendMixedHub]
  by_cases h : x.2=y.2 <;> simp [h,smul_eq_mul]

#print axioms bell_compression
#print axioms bell_pinching_with_reference

end
end FastScramblers
