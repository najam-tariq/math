import NT.QuantumInformation.BellInjection.SpectralTangent
import NT.QuantumInformation.BellInjection.RegularizedEntropy
import NT.QuantumInformation.BellInjection.HaarEntropy

open Finset Matrix
open scoped Classical BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]

def cutOuter (v w : A×B → ℂ) : Matrix A A ℂ := traceOutRight (outer v w)
def cutGram (v : A×B → ℂ) : Matrix A A ℂ := cutOuter v v

def cutColumn (v : A×B → ℂ) (j : B) : A → ℂ := fun i => v (i,j)

def liftCutAct (K : Matrix A A ℂ) (v : A×B → ℂ) : A×B → ℂ :=
  fun p => (K *ᵥ cutColumn v p.2) p.1

lemma cutOuter_col_sum (v w : A×B → ℂ) :
    cutOuter v w = ∑ j : B,outer (cutColumn v j) (cutColumn w j) := by
  ext i k
  simp only [Matrix.sum_apply]
  rfl

lemma trace_cutOuter (K : Matrix A A ℂ) (v w : A×B → ℂ) :
    Matrix.trace (K*cutOuter v w)=star w ⬝ᵥ liftCutAct K v := by
  rw [cutOuter_col_sum,Finset.mul_sum,Matrix.trace_sum]
  simp_rw [trace_mul_outer]
  unfold dotProduct
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

lemma abs_re_trace_cutOuter_le (K : Matrix A A ℂ) (v w : A×B → ℂ) :
    |(Matrix.trace (K*cutOuter v w)).re| ≤ euclideanSize w*euclideanSize (liftCutAct K v) := by
  rw [trace_cutOuter]
  exact (Complex.abs_re_le_norm _).trans (coordinate_inner_bound w (liftCutAct K v))

lemma cutOuter_conjTranspose (v w : A×B → ℂ) : (cutOuter v w)ᴴ=cutOuter w v := by
  ext i j
  change star (∑ k : B,v (j,k)*star (w (i,k))) = ∑ k : B,w (i,k)*star (v (j,k))
  simp only [star_sum,StarMul.star_mul,star_star]

lemma trace_cutOuter_re_symm {K : Matrix A A ℂ} (hK : K.IsHermitian) (v w : A×B → ℂ) :
    (Matrix.trace (K*cutOuter v w)).re=(Matrix.trace (K*cutOuter w v)).re := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (K*cutOuter v w))
  rw [Matrix.conjTranspose_mul,cutOuter_conjTranspose,hK.eq,Matrix.trace_mul_comm _ K] at h
  exact h.symm

lemma cutGram_add (v w : A×B → ℂ) :
    cutGram (v+w)-cutGram v=cutOuter v w+cutOuter w v+cutGram w := by
  ext i j
  unfold cutGram cutOuter traceOutRight
  simp only [Matrix.sub_apply,Matrix.add_apply,outer,Pi.add_apply,star_add,add_mul,mul_add,
    Finset.sum_add_distrib]
  ring

lemma cutGram_trace (v : A×B → ℂ) : (cutGram v).trace=(euclideanSize v:ℂ)^2 := by
  unfold cutGram cutOuter
  rw [traceOutRight_trace,trace_outer_self_size]

lemma cutGram_posSemidef (v : A×B → ℂ) : (cutGram v).PosSemidef :=
  traceOutRight_outer_posSemidef v

lemma cutGram_lift (K : Matrix A A ℂ) (v : A×B → ℂ) :
    cutGram (liftCutAct K v)=K*cutGram v*Kᴴ := by
  unfold cutGram
  rw [cutOuter_col_sum,cutOuter_col_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact outer_output K (cutColumn v j)

lemma euclideanSize_liftCut_sq (K : Matrix A A ℂ) (v : A×B → ℂ) :
    euclideanSize (liftCutAct K v)^2 =
      (Matrix.trace ((Kᴴ*K)*cutGram v)).re := by
  have h := cutGram_trace (liftCutAct K v)
  rw [cutGram_lift,Matrix.trace_mul_cycle] at h
  exact_mod_cast (congrArg Complex.re h).symm

lemma cfc_sq_real_matrix {P : Matrix A A ℂ} (hP : P.IsHermitian) (g : ℝ → ℝ) :
    cfc g P*cfc g P = cfc (fun x => (g x)^2) P := by
  rw [hP.cfc_eq g,hP.cfc_eq (fun x => (g x)^2),Matrix.IsHermitian.cfc,Matrix.IsHermitian.cfc,
    ← map_mul,Matrix.diagonal_mul_diagonal]
  congr 1
  apply congrArg Matrix.diagonal
  funext i
  change (g (hP.eigenvalues i):ℂ)*(g (hP.eigenvalues i):ℂ) =
    Complex.ofReal ((g (hP.eigenvalues i))^2)
  rw [pow_two,Complex.ofReal_mul]

lemma sum_eigenvalues_eq_re_trace {P : Matrix A A ℂ} (hP : P.IsHermitian) :
    (∑ i,hP.eigenvalues i)=P.trace.re := by
  have h := hP.trace_eq_sum_eigenvalues
  change P.trace=∑ i,Complex.ofReal (hP.eigenvalues i) at h
  rw [← Complex.ofReal_sum] at h
  rw [h,Complex.ofReal_re]

lemma cutGram_eigenvalues_le_one (v : A×B → ℂ) (hv : euclideanSize v≤1) :
    ∀ i,(cutGram_posSemidef v).isHermitian.eigenvalues i≤1 := by
  let h := cutGram_posSemidef v
  have ht := sum_eigenvalues_eq_re_trace h.isHermitian
  rw [cutGram_trace,← Complex.ofReal_pow,Complex.ofReal_re] at ht
  have hs : euclideanSize v^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (euclideanSize_nonneg _) zero_le_one).mpr hv
  intro i
  exact (Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)).trans (ht.trans_le hs)

/-- The lifted slope applied to a purification has norm logarithmic
in the cut dimension, uniformly as the regularization vanishes. -/
theorem entropyReg_lifted_slope_le (v : A×B → ℂ) (hv : euclideanSize v≤1)
    {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    euclideanSize (liftCutAct (cfc (entropyRegSlope ε) (cutGram v)) v) ≤
      10*(1+Real.log (Fintype.card A:ℝ)) := by
  let P := cutGram v
  let g := entropyRegSlope ε
  let K := cfc g P
  have hP := cutGram_posSemidef v
  have hK : IsSelfAdjoint K := cfc_predicate g P
  have ht : (∑ i,hP.isHermitian.eigenvalues i)≤1 := by
    rw [sum_eigenvalues_eq_re_trace,cutGram_trace,← Complex.ofReal_pow,Complex.ofReal_re]
    simpa only [one_pow] using (sq_le_sq₀ (euclideanSize_nonneg _) zero_le_one).mpr hv
  have hN : 1≤(Fintype.card A:ℝ) := by exact_mod_cast (show 1≤Fintype.card A from Fintype.card_pos)
  have hC : 0≤10*(1+Real.log (Fintype.card A:ℝ)) := by linarith [Real.log_nonneg hN]
  apply (sq_le_sq₀ (euclideanSize_nonneg _) hC).mp
  rw [euclideanSize_liftCut_sq]
  change (Matrix.trace ((Kᴴ*K)*P)).re ≤ _
  rw [show Kᴴ=K from hK,show K*K=cfc (fun x => (g x)^2) P from cfc_sq_real_matrix hP.isHermitian g,
    trace_cfc_self_mul_re hP.isHermitian]
  simp_rw [mul_comm ((g _)^2)]
  exact entropyReg_slope_moment hP.eigenvalues_nonneg ht hε hε₁

lemma trace_cfc_mul_posSemidef_le {P Q : Matrix A A ℂ} (hP : P.IsHermitian)
    (hQ : Q.PosSemidef) (g : ℝ → ℝ) (C : ℝ) (h : ∀ i,g (hP.eigenvalues i)≤C) :
    (Matrix.trace (cfc g P*Q)).re ≤ C*Q.trace.re := by
  have hidentity := trace_cfc_mul_re_overlap hP hQ.isHermitian g id
  rw [cfc_id (p := IsSelfAdjoint) ℝ Q (ha := hQ.isHermitian)] at hidentity
  rw [hidentity,← sum_eigenvalues_eq_re_trace hQ.isHermitian,Finset.mul_sum]
  calc
    _ ≤ ∑ i,∑ j,spectralOverlap hP hQ.isHermitian i j*(C*hQ.isHermitian.eigenvalues j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h i) (hQ.eigenvalues_nonneg j))
          (spectralOverlap_nonneg hP hQ.isHermitian i j)))
    _ = _ := spectralOverlap_sum_cols hP hQ.isHermitian _

def cutEntropyReg (ε : ℝ) (v : A×B → ℂ) : ℝ :=
  (Matrix.trace (cfc (entropyReg ε) (cutGram v))).re

/-- Finite upper increment for entropy on the unit ball of purifications.
The linear coefficient is independent of the regularization; the
quadratic term will disappear when a segment is subdivided. -/
theorem cutEntropyReg_increment (v w : A×B → ℂ) (hv : euclideanSize v≤1)
    {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    cutEntropyReg ε (v+w)-cutEntropyReg ε v ≤
      (20*(1+Real.log (Fintype.card A:ℝ)))*euclideanSize w+
        (2+|Real.log ε|)*euclideanSize w^2 := by
  let P := cutGram v
  let Q := cutGram (v+w)
  let K := cfc (entropyRegSlope ε) P
  have hP := cutGram_posSemidef v
  have hQ := cutGram_posSemidef (v+w)
  have hK : IsSelfAdjoint K := cfc_predicate _ _
  have ht := trace_cfc_tangent_of_pointwise hP.isHermitian hQ.isHermitian (entropyReg ε)
    (entropyRegSlope ε) (fun i j =>
      entropyReg_tangent hε (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg j))
  change cutEntropyReg ε (v+w)-cutEntropyReg ε v ≤ (Matrix.trace (K*(cutGram (v+w)-cutGram v))).re at ht
  rw [cutGram_add,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,
    Complex.add_re,Complex.add_re,trace_cutOuter_re_symm hK.isHermitian v w] at ht
  have hl := entropyReg_lifted_slope_le v hv hε hε₁
  have hc : (Matrix.trace (K*cutOuter w v)).re ≤
      euclideanSize w*(10*(1+Real.log (Fintype.card A:ℝ))) := by
    rw [trace_cutOuter_re_symm hK.isHermitian w v]
    exact (le_abs_self _).trans ((abs_re_trace_cutOuter_le K v w).trans
      (mul_le_mul_of_nonneg_left hl (euclideanSize_nonneg _)))
  have hq := trace_cfc_mul_posSemidef_le hP.isHermitian (cutGram_posSemidef w)
    (entropyRegSlope ε) (2+|Real.log ε|) (fun i => (le_abs_self _).trans
      (entropyRegSlope_abs_bound hε hε₁ (hP.eigenvalues_nonneg i) (cutGram_eigenvalues_le_one v hv i)))
  change (Matrix.trace (K*cutGram w)).re ≤ _ at hq
  rw [cutGram_trace,← Complex.ofReal_pow,Complex.ofReal_re] at hq
  linarith only [ht,hc,hq]

#print axioms entropyReg_lifted_slope_le
#print axioms cutEntropyReg_increment

end
end FastScramblers
