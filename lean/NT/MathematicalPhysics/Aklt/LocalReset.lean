import NT.MathematicalPhysics.Aklt.SpinExpectationReality
import Mathlib.Analysis.Matrix.Order

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.LocalAlgebra

open FiniteTensor

section Finite

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The local operation |ψ⟩⟨j| used in the replacement argument. -/
noncomputable def resetOp (ψ : I → ℂ) (j : I) : Matrix I I ℂ :=
  vecMulVec ψ (Pi.single j 1)

theorem resetOp_annihilated (H : Matrix I I ℂ) (ψ : I → ℂ)
    (hψ : H *ᵥ ψ=0) (j : I) : H * resetOp ψ j=0 := by
  rw [resetOp,mul_vecMulVec,hψ,zero_vecMulVec]

private theorem resetOp_adjoint_product (ψ : I → ℂ)
    (hu : ∑ i, Complex.normSq (ψ i)=1) (j : I) :
    (resetOp ψ j)ᴴ * resetOp ψ j = Matrix.single j j 1 := by
  have hn : star ψ ⬝ᵥ ψ = 1 := by
    have he : (star ψ ⬝ᵥ ψ) = ((∑ i, Complex.normSq (ψ i) : ℝ):ℂ) := by
      simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum]
      exact sum_congr rfl (fun i _ => by
        rw [mul_comm,show star (ψ i)=conj (ψ i) from rfl]
        exact Complex.mul_conj _)
    rw [he,hu,Complex.ofReal_one]
  rw [resetOp,conjTranspose_vecMulVec,vecMulVec_mul_vecMulVec,hn,one_smul]
  ext a b
  by_cases ha : a=j
  · subst a
    by_cases hb : b=j
    · subst b; simp [vecMulVec_apply,Matrix.single]
    · simp [vecMulVec_apply,Matrix.single,hb,Ne.symm hb]
  · simp [vecMulVec_apply,Matrix.single,ha,Ne.symm ha]

theorem sum_resetOp_adjoint_product (ψ : I → ℂ) (hu : ∑ i, Complex.normSq (ψ i)=1) :
    ∑ j, (resetOp ψ j)ᴴ * resetOp ψ j = 1 := by
  simpa only [resetOp_adjoint_product ψ hu] using (Matrix.sum_single_one (m:=I) (α:=ℂ))

theorem MatrixState.eval_psd_nonneg [Nonempty I] (ω : MatrixState I)
    (P : Matrix I I ℂ) (hP : P.PosSemidef) : 0≤(ω.eval P).re := by
  rw [ω.trace_density,trace_mul_density_spectral P _ ω.density_positive]
  exact sum_nonneg (fun j _ => mul_nonneg (densityWeight_nonneg ω.density_positive j)
    (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (densityMode ω.density_positive j))).1)

end Finite

variable {X K : Type*} [DecidableEq X] [DecidableEq K] [Fintype K]

theorem lift_sub {S T : Finset X} (h : S⊆T) (A B : LocalMatrix K S) :
    lift h (A-B)=lift h A-lift h B := map_sub (liftAlgHom h) A B

theorem lift_sum {S T : Finset X} (h : S⊆T) {J : Type*} (s : Finset J)
    (f : J → LocalMatrix K S) :
    lift h (∑ j∈s, f j)=∑ j∈s, lift h (f j) := map_sum (liftAlgHom h) _ _

theorem lift_posSemidef {S T : Finset X} (h : S⊆T) {A : LocalMatrix K S}
    (hA : A.PosSemidef) : (lift h A).PosSemidef :=
  (hA.kronecker (Matrix.PosSemidef.one :
    (1 : Matrix (Outside S T → K) (Outside S T → K) ℂ).PosSemidef)).submatrix (configSplit h)

theorem lift_effect_complement {S T : Finset X} (h : S⊆T) {A : LocalMatrix K S}
    (hA : (1-A).PosSemidef) : (1-lift h A).PosSemidef := by
  have hp := lift_posSemidef h hA
  rwa [lift_sub,lift_one] at hp

/-- Positivity and normalization of the finite state control the
sum of the conjugated copies of a single crossing effect. -/
theorem reset_effect_bound {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    (ω : MatrixState I) (A : J → Matrix I I ℂ)
    (hA : ∑ j, (A j)ᴴ*A j=1) (P : Matrix I I ℂ) (hP : (1-P).PosSemidef) :
    ∑ j, (ω.eval ((A j)ᴴ*P*A j)).re ≤ 1 := by
  have hQ (j) : 0≤(ω.eval ((A j)ᴴ*(1-P)*A j)).re :=
    ω.eval_psd_nonneg _ (hP.conjTranspose_mul_mul_same _)
  have h := sum_nonneg (s:=(univ : Finset J)) (fun j _ => hQ j)
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,map_sub,Complex.sub_re,sum_sub_distrib] at h
  have hu : (∑ j, (ω.eval ((A j)ᴴ*A j)).re)=1 := by
    rw [←Complex.re_sum,←map_sum,hA,ω.eval_one,Complex.one_re]
  rw [hu] at h
  linarith

/-- The finite energy bound obtained by applying the local
ground-state inequality to every one of the actual reset operators.
The energy is the internal operator plus a sum of crossing effects. -/
theorem reset_energy_bound {I J E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [Fintype E] (ω : MatrixState I)
    (A : J → Matrix I I ℂ) (H : Matrix I I ℂ) (P : E → Matrix I I ℂ)
    (hA : ∑ j, (A j)ᴴ*A j=1) (hH : ∀ j, H*A j=0)
    (hP : ∀ e, (P e).PosSemidef ∧ (1-P e).PosSemidef)
    (hG : ∀ j, 0≤(ω.eval
      ((A j)ᴴ*((H+∑ e, P e)*A j-A j*(H+∑ e, P e)))).re) :
    (ω.eval H).re ≤ (Fintype.card E:ℝ) := by
  let C := ∑ e, P e
  let B := H+C
  have hG' (j) : 0≤(ω.eval ((A j)ᴴ*(B*A j-A j*B))).re := hG j
  have h := sum_nonneg (s:=(univ : Finset J)) (fun j _ => hG' j)
  simp only [Matrix.mul_sub,map_sub,Complex.sub_re,sum_sub_distrib] at h
  have h1 : (∑ j, (ω.eval ((A j)ᴴ*(A j*B))).re) = (ω.eval B).re := by
    simp_rw [←Matrix.mul_assoc]
    rw [←Complex.re_sum,←map_sum,←Matrix.sum_mul,hA,Matrix.one_mul]
  have h2 (j) : (A j)ᴴ*(B*A j)=(A j)ᴴ*(C*A j) := by
    change (A j)ᴴ*((H+C)*A j)=(A j)ᴴ*(C*A j)
    rw [Matrix.add_mul,hH j,zero_add]
  simp_rw [h1,h2] at h
  have h3 :
      (∑ j, (ω.eval ((A j)ᴴ*(C*A j))).re)=
        ∑ e : E, ∑ j : J, (ω.eval ((A j)ᴴ*P e*A j)).re := by
    simp_rw [C,Matrix.sum_mul,Matrix.mul_sum,map_sum,Complex.re_sum,←Matrix.mul_assoc]
    exact sum_comm
  rw [h3] at h
  have h4 : (∑ e : E, ∑ j : J, (ω.eval ((A j)ᴴ*P e*A j)).re) ≤ (Fintype.card E:ℝ) := by
    calc
      _ ≤ ∑ _e : E, (1:ℝ) := sum_le_sum (fun e _ => reset_effect_bound ω A hA _ (hP e).2)
      _ = _ := by simp
  have hc : 0 ≤ (ω.eval C).re := by
    simp only [C,map_sum,Complex.re_sum]
    exact sum_nonneg (fun e _ => ω.eval_psd_nonneg _ (hP e).1)
  have he : (ω.eval B).re=(ω.eval H).re+(ω.eval C).re := by simp [B]
  rw [he] at h
  linarith

#print axioms sum_resetOp_adjoint_product
#print axioms lift_posSemidef
#print axioms reset_energy_bound

end AKLT.LocalAlgebra
