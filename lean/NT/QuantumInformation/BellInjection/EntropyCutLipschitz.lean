import NT.QuantumInformation.BellInjection.EntropyCutTangent
import Mathlib.Analysis.SpecificLimits.Basic

open Finset Matrix Filter WithLp
open scoped Classical BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator Topology NNReal
namespace FastScramblers
noncomputable section

/-- A uniformly quadratic error in a one-sided increment disappears
by repeatedly bisecting chords within the unit ball. This uses no
differentiability assumption at rank-deficient points. -/
theorem unitBall_increment_of_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (L C : ℝ)
    (h : ∀ x y,‖x‖≤1 → ‖y‖≤1 → f y-f x ≤ L*‖y-x‖+C*‖y-x‖^2)
    (x y : E) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    f y-f x ≤ L*‖y-x‖ := by
  have hn (n : ℕ) : ∀ x y : E,‖x‖≤1 → ‖y‖≤1 →
      f y-f x ≤ L*‖y-x‖+C*(1/2:ℝ)^n*‖y-x‖^2 := by
    induction n with
    | zero => intro a b ha hb; simpa only [pow_zero,mul_one] using h a b ha hb
    | succ n ih =>
        intro a b ha hb
        let m : E := (1/2:ℝ) • (a+b)
        have hm : ‖m‖≤1 := by
          rw [show m=(1/2:ℝ) • (a+b) from rfl,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
          linarith only [norm_add_le a b,ha,hb]
        have ham : m-a=(1/2:ℝ) • (b-a) := by unfold m; module
        have hmb : b-m=(1/2:ℝ) • (b-a) := by unfold m; module
        have hal : ‖m-a‖=(1/2:ℝ)*‖b-a‖ := by
          rw [ham,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
        have har : ‖b-m‖=(1/2:ℝ)*‖b-a‖ := by
          rw [hmb,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
        have h₁ := ih a m ha hm
        have h₂ := ih m b hm hb
        rw [hal] at h₁
        rw [har] at h₂
        rw [pow_succ]
        nlinarith only [h₁,h₂]
  have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr : Tendsto (fun n : ℕ => L*‖y-x‖+C*(1/2:ℝ)^n*‖y-x‖^2)
      atTop (𝓝 (L*‖y-x‖)) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      (tendsto_const_nhds (x := L*‖y-x‖)).add
        (((tendsto_const_nhds (x := C)).mul hpow).mul (tendsto_const_nhds (x := ‖y-x‖^2)))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hr (fun n => hn n x y hx hy)

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]

lemma cutEntropyReg_approx {ε : ℝ} (hε : 0<ε) (v : A×B → ℂ) :
    0≤vonNeumannEntropy (cutGram v)-cutEntropyReg ε v ∧
      vonNeumannEntropy (cutGram v)-cutEntropyReg ε v ≤ (Fintype.card A:ℝ)*ε := by
  let h := cutGram_posSemidef v
  unfold cutEntropyReg
  rw [vonNeumannEntropy_eq_eigenvalues h.isHermitian,trace_cfc_re_sum h.isHermitian,
    probabilityEntropy,← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun i _ => (entropyReg_approx hε (h.eigenvalues_nonneg i)).1)
  · have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
      (entropyReg_approx hε (h.eigenvalues_nonneg i)).2)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh

def entropyCutLipschitzConstant (A : Type*) [Fintype A] [Nonempty A] : ℝ≥0 :=
  ⟨20*(1+Real.log (Fintype.card A:ℝ)),by
    have hN : 1≤(Fintype.card A:ℝ) := by
      exact_mod_cast (show 1≤Fintype.card A from Fintype.card_pos)
    linarith [Real.log_nonneg hN]⟩

lemma euclideanSize_ofLp {I : Type*} [Fintype I] [DecidableEq I] (v : EuclideanSpace ℂ I) :
    euclideanSize (WithLp.ofLp v)=‖v‖ := by
  unfold euclideanSize
  rw [WithLp.toLp_ofLp]

/-- The true von Neumann entropy of the reduced state is Lipschitz
on the unit ball of purifications, with an explicit logarithmic constant. -/
theorem cutEntropy_unitBall_le
    (x y : EuclideanSpace ℂ (A×B)) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    vonNeumannEntropy (cutGram (WithLp.ofLp y))-vonNeumannEntropy (cutGram (WithLp.ofLp x)) ≤
      (entropyCutLipschitzConstant A:ℝ)*‖y-x‖ := by
  let L : ℝ := entropyCutLipschitzConstant A
  have hreg {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
      cutEntropyReg ε (WithLp.ofLp y)-cutEntropyReg ε (WithLp.ofLp x) ≤ L*‖y-x‖ := by
    apply unitBall_increment_of_quadratic (fun v : EuclideanSpace ℂ (A×B) =>
      cutEntropyReg ε (WithLp.ofLp v)) L (2+|Real.log ε|) _ x y hx hy
    intro a b ha _
    have hn : euclideanSize (WithLp.ofLp a)≤1 := by rwa [euclideanSize_ofLp]
    have h := cutEntropyReg_increment (WithLp.ofLp a) (WithLp.ofLp (b-a)) hn hε hε₁
    rw [euclideanSize_ofLp,← WithLp.ofLp_add,add_sub_cancel] at h
    exact h
  let ε := fun n : ℕ => (1/2:ℝ)^n
  have hp (n : ℕ) : 0<ε n := pow_pos (by norm_num) _
  have he (n : ℕ) : ε n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn (n : ℕ) :
      vonNeumannEntropy (cutGram (WithLp.ofLp y))-vonNeumannEntropy (cutGram (WithLp.ofLp x)) ≤
        L*‖y-x‖+(Fintype.card A:ℝ)*ε n := by
    have hy' := (cutEntropyReg_approx (hp n) (WithLp.ofLp y)).2
    have hx' := (cutEntropyReg_approx (hp n) (WithLp.ofLp x)).1
    linarith only [hreg (hp n) (he n),hy',hx']
  have hpow : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => L*‖y-x‖+(Fintype.card A:ℝ)*ε n) atTop (𝓝 (L*‖y-x‖)) :=
    by simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := L*‖y-x‖)).add ((tendsto_const_nhds (x := (Fintype.card A:ℝ))).mul hpow)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hn

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- The actual output-cut entropy observable on the Haar reservoir
sphere has Lipschitz constant 20(1 + log dim(cut)). -/
theorem haarCutEntropy_lipschitz (W : Matrix (A×B) X ℂ) (hW : Wᴴ*W=1) :
    LipschitzWith (entropyCutLipschitzConstant A)
      (fun ξ : ComplexUnitSphere X => vonNeumannEntropy (haarOutputCut W ξ)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro ξ ζ
  let u : EuclideanSpace ℂ (A×B) := WithLp.toLp 2 (W *ᵥ sphereCoordinates X ξ)
  let v : EuclideanSpace ℂ (A×B) := WithLp.toLp 2 (W *ᵥ sphereCoordinates X ζ)
  have hu : ‖u‖≤1 := by
    change euclideanSize (W *ᵥ sphereCoordinates X ξ)≤1
    rw [euclideanSize_mulVec_of_gram W hW,sphereCoordinates_size]
  have hv : ‖v‖≤1 := by
    change euclideanSize (W *ᵥ sphereCoordinates X ζ)≤1
    rw [euclideanSize_mulVec_of_gram W hW,sphereCoordinates_size]
  have hd : ‖u-v‖=dist ξ ζ := by
    change euclideanSize ((W *ᵥ sphereCoordinates X ξ)-(W *ᵥ sphereCoordinates X ζ))=dist ξ ζ
    rw [← Matrix.mulVec_sub,euclideanSize_mulVec_of_gram W hW,sphereCoordinates_size_sub]
  have hl := cutEntropy_unitBall_le v u hv hu
  have hr := cutEntropy_unitBall_le u v hu hv
  rw [hd] at hl
  rw [norm_sub_rev,hd] at hr
  change vonNeumannEntropy (haarOutputCut W ζ)-vonNeumannEntropy (haarOutputCut W ξ) ≤
    (entropyCutLipschitzConstant A:ℝ)*dist ξ ζ at hr
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [hr],hl⟩

#print axioms unitBall_increment_of_quadratic
#print axioms cutEntropy_unitBall_le
#print axioms haarCutEntropy_lipschitz

end
end FastScramblers
