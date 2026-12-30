import NT.QuantumInformation.BellInjection.PurityContraction
import NT.QuantumInformation.BellInjection.BellPinching
import Mathlib.Analysis.CStarAlgebra.Matrix

open Finset Matrix WithLp
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace FastScramblers
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def euclideanSize (a : X→ℂ) : ℝ := ‖(WithLp.toLp 2 a : EuclideanSpace ℂ X)‖

lemma euclideanSize_nonneg (a : X→ℂ) : 0≤euclideanSize a := norm_nonneg _

lemma euclideanSize_sq (a : X→ℂ) : euclideanSize a^2=∑ i,‖a i‖^2 :=
  EuclideanSpace.norm_sq_eq _

lemma euclideanSize_smul (c : ℂ) (a : X→ℂ) :
    euclideanSize (fun i => c*a i)=‖c‖*euclideanSize a := by
  change ‖c • (WithLp.toLp 2 a : EuclideanSpace ℂ X)‖=_
  rw [norm_smul]
  rfl

lemma euclideanSize_mulVec (W : Matrix X X ℂ) (a : X→ℂ) :
    euclideanSize (W *ᵥ a)≤‖W‖*euclideanSize a :=
  Matrix.l2_opNorm_mulVec W (WithLp.toLp 2 a)

lemma opNorm_le_of_size_mulVec (W : Matrix X X ℂ) {b : ℝ}
    (hb : 0≤b) (h : ∀ a : X→ℂ, euclideanSize (W *ᵥ a)≤b*euclideanSize a) :
    ‖W‖≤b := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hb (fun x => ?_)
  have hx := h (WithLp.ofLp x)
  change ‖Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) W (WithLp.toLp 2 (WithLp.ofLp x))‖ ≤
    b * ‖(WithLp.toLp 2 (WithLp.ofLp x) : EuclideanSpace ℂ X)‖ at hx
  simpa only [WithLp.toLp_ofLp] using hx

lemma coordinate_inner_eq (a b : X→ℂ) :
    ⟪(WithLp.toLp 2 a : EuclideanSpace ℂ X), (WithLp.toLp 2 b : EuclideanSpace ℂ X)⟫_ℂ =
      ∑ i, star (a i)*b i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change b i*star (a i)=star (a i)*b i
  exact mul_comm _ _

lemma coordinate_inner_bound (a b : X→ℂ) :
    ‖∑ i,star (a i)*b i‖≤euclideanSize a*euclideanSize b := by
  rw [← coordinate_inner_eq]
  exact norm_inner_le_norm _ _

lemma trace_mul_outer (W : Matrix X X ℂ) (a b : X→ℂ) :
    Matrix.trace (W*outer a b)=∑ i,star (b i)*(W *ᵥ a) i := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,Matrix.mul_apply,outer,Matrix.mulVec, dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The finite trace-norm upper bound in its dual operator-norm form:
every contraction used as a trace test gives at most the stated
bound. This definition avoids a choice of singular vectors. -/
def TraceBound (M : Matrix X X ℂ) (b : ℝ) : Prop :=
  ∀ W : Matrix X X ℂ, ‖W‖≤1 → ‖Matrix.trace (W*M)‖≤b

lemma TraceBound.mono {M : Matrix X X ℂ} {b c : ℝ} (h : TraceBound M b) (hc : b≤c) :
    TraceBound M c := fun W hW => (h W hW).trans hc

lemma TraceBound.nonneg {M : Matrix X X ℂ} {b : ℝ} (h : TraceBound M b) : 0≤b :=
  (norm_nonneg _).trans (h 0 (by simp))

lemma traceBound_outer (a b : X→ℂ) : TraceBound (outer a b) (euclideanSize a*euclideanSize b) := by
  intro W hW
  rw [trace_mul_outer]
  calc
    _ ≤ euclideanSize b*euclideanSize (W *ᵥ a) := coordinate_inner_bound _ _
    _ ≤ euclideanSize b*(‖W‖*euclideanSize a) :=
      mul_le_mul_of_nonneg_left (euclideanSize_mulVec _ _) (euclideanSize_nonneg _)
    _ ≤ euclideanSize b*(1*euclideanSize a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (euclideanSize_nonneg _))
        (euclideanSize_nonneg _)
    _ = _ := by ring

lemma TraceBound.smul {M : Matrix X X ℂ} {b : ℝ} (h : TraceBound M b) (c : ℂ) :
    TraceBound (c • M) (‖c‖*b) := by
  intro W hW
  rw [mul_smul_comm,Matrix.trace_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h W hW) (norm_nonneg _)

lemma TraceBound.sum {I : Type*} (S : Finset I) (M : I→Matrix X X ℂ) (b : I→ℝ)
    (h : ∀ i∈S, TraceBound (M i) (b i)) :
    TraceBound (∑ i∈S,M i) (∑ i∈S,b i) := by
  intro W hW
  rw [Finset.mul_sum,Matrix.trace_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi W hW)

lemma opNorm_outer_le (a b : X→ℂ) : ‖outer a b‖≤euclideanSize a*euclideanSize b := by
  refine opNorm_le_of_size_mulVec _ (mul_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)) fun x => ?_
  have h : outer a b *ᵥ x = fun i => (∑ j,star (b j)*x j)*a i := by
    funext i
    unfold outer Matrix.mulVec dotProduct
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h,euclideanSize_smul]
  exact (mul_le_mul_of_nonneg_right (coordinate_inner_bound b x) (euclideanSize_nonneg a)).trans_eq (by ring)

lemma TraceBound.opNorm_le {M : Matrix X X ℂ} {b : ℝ} (h : TraceBound M b) : ‖M‖≤b := by
  refine opNorm_le_of_size_mulVec M h.nonneg fun a => ?_
  let z := M *ᵥ a
  by_cases hzero : euclideanSize a*euclideanSize z=0
  · rcases mul_eq_zero.mp hzero with ha|hz
    · have ha' : a=0 := by
        have hh : (WithLp.toLp 2 a : EuclideanSpace ℂ X)=0 := norm_eq_zero.mp ha
        exact congrArg WithLp.ofLp hh
      simp [ha',euclideanSize,Matrix.mulVec_zero]
    · rw [← show z=M *ᵥ a from rfl,hz]
      exact mul_nonneg h.nonneg (euclideanSize_nonneg _)
  · let q := euclideanSize a*euclideanSize z
    have hq : 0<q := (mul_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)).lt_of_ne (Ne.symm hzero)
    let W := (q:ℂ)⁻¹ • outer a z
    have hW : ‖W‖≤1 := by
      change ‖(q:ℂ)⁻¹ • outer a z‖≤1
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.le]
      exact (inv_mul_le_one₀ hq).mpr (opNorm_outer_le a z)
    have hh := h W hW
    change ‖Matrix.trace (((q:ℂ)⁻¹ • outer a z)*M)‖≤b at hh
    rw [smul_mul_assoc,Matrix.trace_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hq.le,Matrix.trace_mul_comm,trace_mul_outer] at hh
    have hz : (∑ i,star (z i)*z i)=(euclideanSize z:ℂ)^2 := by
      rw [← coordinate_inner_eq,inner_self_eq_norm_sq_to_K]
      rfl
    change q⁻¹*‖∑ i,star (z i)*z i‖≤b at hh
    rw [hz,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (euclideanSize_nonneg z)] at hh
    have hh' := (inv_mul_le_iff₀ hq).mp hh
    change euclideanSize z≤b*euclideanSize a
    have hzpos : 0<euclideanSize z := (euclideanSize_nonneg _).lt_of_ne (fun hz => hzero (by rw [← hz,mul_zero]))
    rw [show b*euclideanSize a=(b*euclideanSize a) from rfl]
    exact (mul_le_mul_iff_of_pos_right hzpos).mp (by
      rw [←pow_two]
      exact hh'.trans_eq (by unfold q; ring))

lemma hermitian_idempotent_opNorm {P : Matrix X X ℂ} (hP : Pᴴ=P) (hI : P*P=P) :
    ‖P‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP,hI] at h
  by_contra! hn
  nlinarith only [h,mul_lt_mul_of_pos_right hn (zero_lt_one.trans hn)]

#print axioms traceBound_outer
#print axioms TraceBound.opNorm_le
#print axioms hermitian_idempotent_opNorm

end
end FastScramblers
