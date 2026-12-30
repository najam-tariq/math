import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

open Matrix Finset
namespace FixedFractionBell
noncomputable section

abbrev Hub := Bool × Bool
abbrev Label := Bool × Bool

def sign (s : Bool) : ℂ := if s then 1 else -1

def XX : Matrix Hub Hub ℂ := fun i j => if i = (!j.1,!j.2) then 1 else 0
def ZZ : Matrix Hub Hub ℂ := fun i j => if i=j then sign i.1*sign i.2 else 0
def K : Matrix Hub Hub ℂ := XX+(2:ℂ) • ZZ

/-- Simultaneous spectral projector for the XX and ZZ eigenvalues
specified by the two sign labels. -/
def bellProjector (p : Label) : Matrix Hub Hub ℂ :=
  (4:ℂ)⁻¹ • ((1+sign p.1 • XX)*(1+sign p.2 • ZZ))

def eigenenergy (p : Label) : ℂ := sign p.1+2*sign p.2

macro "bell_entries" : tactic =>
  `(tactic| simp [K,XX,ZZ,bellProjector,eigenenergy,sign,Matrix.mul_apply,Matrix.one_apply,
    Matrix.smul_apply,Matrix.add_apply,Matrix.trace,Matrix.diag_apply,
    Fintype.sum_prod_type,Fintype.sum_bool,smul_eq_mul] <;> norm_num)

theorem paulis_commute : XX*ZZ=ZZ*XX := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> bell_entries

set_option maxHeartbeats 1000000 in
theorem bell_projector_spectrum (p : Label) : K*bellProjector p=eigenenergy p • bellProjector p := by
  rcases p with ⟨x,y⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> bell_entries

set_option maxHeartbeats 1000000 in
theorem bell_projector_idempotent (p : Label) : bellProjector p*bellProjector p=bellProjector p := by
  rcases p with ⟨x,y⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> bell_entries

theorem bell_projector_sum : (∑ p : Label,bellProjector p)=(1 : Matrix Hub Hub ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [Matrix.sum_apply] <;> bell_entries

theorem bell_projector_one_site (p : Label) (i j : Bool) :
    (∑ c : Bool,bellProjector p (i,c) (j,c))=if i=j then (1:ℂ)/2 else 0 := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> cases i <;> cases j <;> bell_entries

/-- A one-qubit matrix with a fresh, exactly maximally mixed hub. -/
def appendMixed (M : Matrix Bool Bool ℂ) : Matrix Hub Hub ℂ :=
  fun i j => if i.2=j.2 then M i.1 j.1/2 else 0

/-- Unnormalized coefficient vector of a Bell basis element,
with a positive coefficient on the first-qubit-false site. -/
def bellCoeff (p : Label) (x : Hub) : ℂ :=
  if (x.1 == x.2) = p.2 then (if x.1 then sign p.1 else 1) else 0

set_option maxHeartbeats 1000000 in
lemma bell_projector_entry (p : Label) (i j : Hub) :
    bellProjector p i j=bellCoeff p i*bellCoeff p j/2 := by
  rcases p with ⟨x,y⟩
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bellCoeff,bellProjector,XX,ZZ,sign,Matrix.mul_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.add_apply,Fintype.sum_prod_type,smul_eq_mul] <;> norm_num

lemma coeff_mixed (p : Label) (M : Matrix Bool Bool ℂ) :
    (∑ x : Hub,∑ y : Hub,bellCoeff p x*appendMixed M x y*bellCoeff p y)=M.trace/2 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [bellCoeff,appendMixed,sign,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type] <;> ring

lemma bell_sandwich_entry (P M : Matrix Hub Hub ℂ) (i j : Hub) :
    (P*M*P) i j=∑ x : Hub,∑ y : Hub,P i x*M x y*P y j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.mul_sum,mul_assoc]

lemma bell_block_pinching (p : Label) (M : Matrix Bool Bool ℂ) :
    bellProjector p*appendMixed M*bellProjector p=(M.trace/4) • bellProjector p := by
  ext i j
  rw [bell_sandwich_entry,Matrix.smul_apply,smul_eq_mul,bell_projector_entry]
  calc
    _ = (bellCoeff p i*bellCoeff p j/4) *
        (∑ x : Hub,∑ y : Hub,bellCoeff p x*appendMixed M x y*bellCoeff p y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [bell_projector_entry,bell_projector_entry]
      ring
    _ = _ := by rw [coeff_mixed]; ring

theorem local_bell_pinching (M : Matrix Bool Bool ℂ) :
    (∑ p : Label,bellProjector p*appendMixed M*bellProjector p) =
      (M.trace/4) • (1 : Matrix Hub Hub ℂ) := by
  simp_rw [bell_block_pinching]
  rw [← Finset.smul_sum,bell_projector_sum]

/-- For any reference and any matrix on reference and input, even
off-diagonal reference blocks stay intact in the contraction. -/
theorem referenced_bell_pinching {R : Type*} (ρ : Matrix (R×Bool) (R×Bool) ℂ) (r s : R) :
    let A : Matrix Bool Bool ℂ := fun i j => ρ (r,i) (s,j)
    (∑ p : Label,bellProjector p*appendMixed A*bellProjector p) =
      ((∑ i : Bool,ρ (r,i) (s,i))/4) • (1 : Matrix Hub Hub ℂ) :=
  local_bell_pinching _

#print axioms paulis_commute
#print axioms bell_projector_spectrum
#print axioms bell_projector_idempotent
#print axioms bell_projector_sum
#print axioms bell_projector_one_site
#print axioms referenced_bell_pinching
end
end FixedFractionBell
