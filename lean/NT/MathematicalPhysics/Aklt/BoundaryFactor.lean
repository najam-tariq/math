import NT.MathematicalPhysics.Aklt.LatticeDiagonal
import NT.MathematicalPhysics.Aklt.Bloch

open Finset MvPolynomial Complex
open scoped BigOperators

namespace AKLT.ManySite

variable {V : Type*} [LinearOrder V]

def spinorValue (x : V → Spinor) (i : V × Bool) : ℂ :=
  if i.2 then (x i.1).v else (x i.1).u

noncomputable def spinorEval (x : V → Spinor) (P : SpinPoly V ℂ) : ℂ :=
  MvPolynomial.eval (spinorValue x) P

theorem spinorEval_singlet (x : V → Spinor) (e : Bond V) :
    spinorEval x (singlet e) = (x e.lo).singlet (x e.hi) := by
  simp [spinorEval,singlet,spinorValue,Spinor.singlet]

/-- The boundary quotient's value does not see any fully matched
site, even if the boundary form is not a product. -/
theorem spinorEval_depends_only_boundary (E : Finset (Bond V)) (z : ℕ)
    (Q : SpinPoly V ℂ)
    (hQ : ∀ v, internalDegree E v=z → ∀ b : Bool, (v,b) ∉ Q.vars)
    (x y : V → Spinor) (hxy : ∀ v, internalDegree E v ≠ z → x v=y v) :
    spinorEval x Q=spinorEval y Q := by
  apply MvPolynomial.eval₂_congr
  intro i m hi hm
  have hvar := (MvPolynomial.mem_vars i).mpr ⟨m,mem_support_iff.mpr hm,hi⟩
  have hne : internalDegree E i.1 ≠ z := fun h =>
    hQ i.1 h i.2 (show (i.1,i.2) ∈ Q.vars from hvar)
  simp [spinorValue,hxy i.1 hne]

noncomputable def staggeredDirection (ε : V → ℝ) (x : V → Spinor) (v : V) : Vec3 :=
  fun j => ε v*(x v).bloch j

/-- The pointwise squared coherent amplitude of a finite common
diagonal-kernel state is exactly a boundary weight times all the
classical staggered bond factors. Hilbert-space resolution of
identity is a separate step; this is an equality of amplitudes on
arbitrary normalized spinors. -/
theorem diagonal_kernel_boundary_weight (E : Finset (Bond V)) (z : ℕ)
    (ψ : SpinPoly V ℂ) (hψ₀ : ψ ≠ 0)
    (hψ : ∀ v, IsWeightedHomogeneous (siteWeight v) ψ z)
    (hdiag : ∀ e ∈ E, bondDiagonal e ψ = 0)
    (ε : V → ℝ) (hε : ∀ e ∈ E, ε e.lo*ε e.hi = -1) :
    ∃ Q : SpinPoly V ℂ, ψ = bondProduct ℂ E * Q ∧
      (∀ x y : V → Spinor, (∀ v, internalDegree E v ≠ z → x v = y v) →
        spinorEval x Q=spinorEval y Q) ∧
      ∀ x : V → Spinor, (∀ v, (x v).mass=1) →
        normSq (spinorEval x ψ) = normSq (spinorEval x Q) *
          ∏ e ∈ E, (1+dot (staggeredDirection ε x e.lo)
            (staggeredDirection ε x e.hi))/2 := by
  obtain ⟨Q,hQ,_,hBoundary⟩ := (common_diagonal_kernel E ψ hψ₀ hψ).mp hdiag
  refine ⟨Q,hQ,spinorEval_depends_only_boundary E z Q hBoundary,?_⟩
  intro x hx
  have hprod : spinorEval x ψ = (∏ e ∈ E, spinorEval x (singlet e))*spinorEval x Q := by
    rw [hQ]
    simp [spinorEval,bondProduct]
  rw [hprod,normSq_mul, map_prod,mul_comm]
  congr 1
  apply prod_congr rfl
  intro e he
  rw [spinorEval_singlet]
  have h := staggered_bond (x e.lo) (x e.hi) (hx _) (hx _) (ε e.lo) (ε e.hi) (hε e he)
  change normSq ((x e.lo).singlet (x e.hi)) =
    (1 + dot (fun j => ε e.lo * (x e.lo).bloch j) (fun j => ε e.hi * (x e.hi).bloch j))/2
  linarith only [h]

#print axioms spinorEval_depends_only_boundary
#print axioms diagonal_kernel_boundary_weight

end AKLT.ManySite
