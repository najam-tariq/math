import NT.QuantumInformation.BellInjection.EntropyLogMoment

open Finset Matrix
open scoped Classical BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The squared overlaps between the eigenbases of two Hermitian
matrices. Keeping the full finite array avoids any eigenvalue ordering
or differentiability assumptions on eigenvectors. -/
def spectralOverlapUnitary {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    unitary (Matrix A A ℂ) := star hP.eigenvectorUnitary * hQ.eigenvectorUnitary

def spectralOverlap {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (i j : A) : ℝ :=
  Complex.normSq ((spectralOverlapUnitary hP hQ : Matrix A A ℂ) i j)

lemma spectralOverlap_nonneg {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (i j : A) : 0≤spectralOverlap hP hQ i j := Complex.normSq_nonneg _

lemma spectralOverlap_row_sum {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (i : A) : (∑ j,spectralOverlap hP hQ i j)=1 := by
  let Z := spectralOverlapUnitary hP hQ
  have h := congrArg (fun M : Matrix A A ℂ => M i i) (Unitary.coe_mul_star_self Z)
  change ((Z:Matrix A A ℂ)*(Z:Matrix A A ℂ)ᴴ) i i = (1 : Matrix A A ℂ) i i at h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Matrix.one_apply_eq] at h
  change (∑ j,Complex.ofReal (spectralOverlap hP hQ i j))=1 at h
  rw [← Complex.ofReal_sum] at h
  exact_mod_cast h

lemma spectralOverlap_col_sum {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (j : A) : (∑ i,spectralOverlap hP hQ i j)=1 := by
  let Z := spectralOverlapUnitary hP hQ
  have h := congrArg (fun M : Matrix A A ℂ => M j j) (Unitary.coe_star_mul_self Z)
  change ((Z:Matrix A A ℂ)ᴴ*(Z:Matrix A A ℂ)) j j = (1 : Matrix A A ℂ) j j at h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Matrix.one_apply_eq] at h
  change (∑ i,Complex.ofReal (spectralOverlap hP hQ i j))=1 at h
  rw [← Complex.ofReal_sum] at h
  exact_mod_cast h

lemma spectralOverlap_sum_rows {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (u : A → ℝ) : (∑ i,∑ j,spectralOverlap hP hQ i j*u i)=∑ i,u i := by
  simp_rw [← Finset.sum_mul,spectralOverlap_row_sum,one_mul]

lemma spectralOverlap_sum_cols {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (u : A → ℝ) : (∑ i,∑ j,spectralOverlap hP hQ i j*u j)=∑ j,u j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,spectralOverlap_col_sum,one_mul]

lemma trace_cfc_re_sum {P : Matrix A A ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (cfc f P)).re=∑ i,f (hP.eigenvalues i) := by
  rw [hP.cfc_eq f,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  change (∑ i,Complex.ofReal (f (hP.eigenvalues i))).re = _
  rw [← Complex.ofReal_sum,Complex.ofReal_re]

lemma diagonal_spectral_trace {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (a b : A → ℝ) :
    (Matrix.trace (Matrix.diagonal (fun i => (a i:ℂ))*
      ((spectralOverlapUnitary hP hQ : Matrix A A ℂ)*Matrix.diagonal (fun j => (b j:ℂ))*
        (spectralOverlapUnitary hP hQ : Matrix A A ℂ)ᴴ))).re =
      ∑ i,∑ j,spectralOverlap hP hQ i j*(a i*b j) := by
  let Z := (spectralOverlapUnitary hP hQ : Matrix A A ℂ)
  have h : Matrix.trace (Matrix.diagonal (fun i => (a i:ℂ))*
        (Z*Matrix.diagonal (fun j => (b j:ℂ))*Zᴴ)) =
      ∑ i,∑ j,Complex.ofReal (spectralOverlap hP hQ i j*(a i*b j)) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,Matrix.diagonal_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    change (a i:ℂ)*(Z i j*(b j:ℂ)*star (Z i j)) =
      Complex.ofReal (Complex.normSq (Z i j)*(a i*b j))
    rw [Complex.ofReal_mul,Complex.ofReal_mul,← Complex.mul_conj]
    change (a i:ℂ)*(Z i j*(b j:ℂ)*star (Z i j)) =
      Z i j*star (Z i j)*((a i:ℂ)*(b j:ℂ))
    ring
  rw [h]
  simp_rw [← Complex.ofReal_sum,Complex.ofReal_re]

/-- Exact mixed-basis identity for the real trace of two spectral
functions. Each coefficient is a nonnegative squared overlap. -/
theorem trace_cfc_mul_re_overlap {P Q : Matrix A A ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (g f : ℝ → ℝ) :
    (Matrix.trace (cfc g P*cfc f Q)).re =
      ∑ i,∑ j,spectralOverlap hP hQ i j*(g (hP.eigenvalues i)*f (hQ.eigenvalues j)) := by
  rw [hP.cfc_eq g,hQ.cfc_eq f,Matrix.IsHermitian.cfc,Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply,Unitary.conjStarAlgAut_apply]
  let U := (hP.eigenvectorUnitary : Matrix A A ℂ)
  let V := (hQ.eigenvectorUnitary : Matrix A A ℂ)
  let L := Matrix.diagonal (fun i => Complex.ofReal (g (hP.eigenvalues i)))
  let D := Matrix.diagonal (fun j => Complex.ofReal (f (hQ.eigenvalues j)))
  let Z := (spectralOverlapUnitary hP hQ : Matrix A A ℂ)
  have hz : Z=Uᴴ*V := rfl
  have hza : Zᴴ=Vᴴ*U := by rw [hz,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = (Matrix.trace (U*(L*(Uᴴ*(V*(D*Vᴴ)))))).re := by
      change (Matrix.trace ((U*L*Uᴴ)*(V*D*Vᴴ))).re=_
      simp only [Matrix.mul_assoc]
    _ = (Matrix.trace (L*(Z*D*Zᴴ))).re := by
      rw [Matrix.trace_mul_comm U,hza,hz]
      simp only [Matrix.mul_assoc]
    _ = _ := diagonal_spectral_trace hP hQ _ _

lemma trace_cfc_self_mul_re {P : Matrix A A ℂ} (hP : P.IsHermitian) (g : ℝ → ℝ) :
    (Matrix.trace (cfc g P*P)).re = ∑ i,g (hP.eigenvalues i)*hP.eigenvalues i := by
  have h := trace_cfc_mul_re_overlap hP hP g id
  rw [cfc_id (p := IsSelfAdjoint) ℝ P (ha := hP)] at h
  have hz : (spectralOverlapUnitary hP hP : Matrix A A ℂ)=1 := by
    unfold spectralOverlapUnitary
    exact Unitary.coe_star_mul_self hP.eigenvectorUnitary
  rw [h]
  simp only [spectralOverlap,hz,Matrix.one_apply,apply_ite Complex.normSq,Complex.normSq_one,
    Complex.normSq_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,id_eq]

/-- Finite spectral tangent inequality. A scalar supporting line at
each eigenvalue of P gives a trace supporting line at P, even when P
and Q fail to commute. -/
theorem trace_cfc_tangent_of_pointwise {P Q : Matrix A A ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (f g : ℝ → ℝ)
    (h : ∀ i j,f (hQ.eigenvalues j)-f (hP.eigenvalues i) ≤
      g (hP.eigenvalues i)*(hQ.eigenvalues j-hP.eigenvalues i)) :
    (Matrix.trace (cfc f Q)).re-(Matrix.trace (cfc f P)).re ≤
      (Matrix.trace (cfc g P*(Q-P))).re := by
  have hq := trace_cfc_mul_re_overlap hP hQ g id
  rw [cfc_id (p := IsSelfAdjoint) ℝ Q (ha := hQ)] at hq
  rw [trace_cfc_re_sum hP,trace_cfc_re_sum hQ,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,
    trace_cfc_self_mul_re hP,hq]
  let Z := spectralOverlap hP hQ
  let a := hP.eigenvalues
  let b := hQ.eigenvalues
  have hsum :
      (∑ i,∑ j,Z i j*(f (b j)-f (a i))) ≤
        ∑ i,∑ j,Z i j*(g (a i)*(b j-a i)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (h i j) (spectralOverlap_nonneg hP hQ i j)))
  simp only [mul_sub,Finset.sum_sub_distrib,Z] at hsum
  simp only [spectralOverlap_sum_rows,spectralOverlap_sum_cols] at hsum
  change (∑ j,f (b j))-(∑ i,f (a i)) ≤
    (∑ i,∑ j,Z i j*(g (a i)*b j))-(∑ i,g (a i)*a i)
  exact hsum

#print axioms trace_cfc_mul_re_overlap
#print axioms trace_cfc_tangent_of_pointwise

end
end FastScramblers
