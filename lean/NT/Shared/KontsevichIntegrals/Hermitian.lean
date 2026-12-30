import NT.Shared.KontsevichIntegrals.WickResidual
import Mathlib.LinearAlgebra.Matrix.Trace

namespace KontsevichPotential

open MvPolynomial Matrix
open scoped BigOperators NNReal Matrix

noncomputable section

abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Coord (n : ℕ) := Fin n ⊕ (Upper n × Bool)

variable {n : ℕ}

def coordinatePrecision (lam : Fin n → ℝ≥0) : Coord n → ℝ≥0 :=
  Sum.elim lam fun p => lam p.1.val.1+lam p.1.val.2

def coordinateVariance (lam : Fin n → ℝ≥0) (i : Coord n) : ℝ≥0 :=
  (coordinatePrecision lam i)⁻¹

def traceWeight : Coord n → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)

def diagVar (i : Fin n) : Poly (Coord n) := X (.inl i)

def realVar (e : Upper n) : Poly (Coord n) := X (.inr (e,false))

def imagVar (e : Upper n) : Poly (Coord n) := X (.inr (e,true))

def hermitianEntry (i j : Fin n) : Poly (Coord n) :=
  if h : i < j then realVar ⟨(i,j),h⟩ + C Complex.I * imagVar ⟨(i,j),h⟩
  else if h : j < i then realVar ⟨(j,i),h⟩ - C Complex.I * imagVar ⟨(j,i),h⟩
  else diagVar i

def hermitianPoly (n : ℕ) : Matrix (Fin n) (Fin n) (Poly (Coord n)) :=
  Matrix.of hermitianEntry

@[simp] theorem hermitianEntry_diag (i : Fin n) : hermitianEntry i i=diagVar i := by
  simp [hermitianEntry]

theorem hermitianEntry_upper {i j : Fin n} (h : i<j) :
    hermitianEntry i j=realVar ⟨(i,j),h⟩+C Complex.I*imagVar ⟨(i,j),h⟩ := by
  simp only [hermitianEntry,dif_pos h]

theorem hermitianEntry_lower {i j : Fin n} (h : i<j) :
    hermitianEntry j i=realVar ⟨(i,j),h⟩-C Complex.I*imagVar ⟨(i,j),h⟩ := by
  simp only [hermitianEntry,dif_neg h.asymm,dif_pos h]

theorem trace_linearObservable (n : ℕ) :
    (hermitianPoly n).trace=linearObservable (traceWeight (n := n)) := by
  simp [Matrix.trace,Matrix.diag_apply,hermitianPoly,linearObservable,traceWeight,
    Fintype.sum_sum_type,diagVar]

def traceCubic (n : ℕ) : Poly (Coord n) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    hermitianEntry i j*hermitianEntry j k*hermitianEntry k i

theorem traceCubic_eq_trace (n : ℕ) :
    traceCubic n=((hermitianPoly n)^3).trace := by
  simp only [traceCubic,Matrix.trace,Matrix.diag_apply,pow_succ,pow_zero,one_mul,
    Matrix.mul_apply,Finset.sum_mul,hermitianPoly,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem direction_hermitianEntry (lam : Fin n → ℝ≥0) (i j : Fin n) :
    direction (coordinateVariance lam) traceWeight (hermitianEntry i j)=
      if i=j then C ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ) else 0 := by
  by_cases hij : i=j
  · subst j
    simp [diagVar,hermitianEntry_diag,coordinateVariance,coordinatePrecision,
      traceWeight,direction_X]
  · rw [if_neg hij]
    have hRe (e : Upper n) :
        direction (coordinateVariance lam) traceWeight (realVar e)=0 := by
      simp [realVar,direction_X,traceWeight]
    have hIm (e : Upper n) :
        direction (coordinateVariance lam) traceWeight (C Complex.I*imagVar e)=0 := by
      simp [imagVar,direction_mul,direction_C,direction_X,traceWeight]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hermitianEntry_upper h,map_add,hRe,hIm,add_zero]
    · rw [hermitianEntry_lower h,map_sub,hRe,hIm,sub_zero]

theorem direction_direction_hermitianEntry (lam : Fin n → ℝ≥0) (i j : Fin n) :
    direction (coordinateVariance lam) traceWeight
      (direction (coordinateVariance lam) traceWeight (hermitianEntry i j))=0 := by
  rw [direction_hermitianEntry]
  split
  · exact direction_C _ _ _
  · exact map_zero _

private theorem third_direction_product {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (t : ι → ℂ) (p q r : Poly ι)
    (hp : direction w t (direction w t p)=0) (hq : direction w t (direction w t q)=0)
    (hr : direction w t (direction w t r)=0) :
    direction w t (direction w t (direction w t (p*q*r))) =
      6*direction w t p*direction w t q*direction w t r := by
  simp only [direction_mul,map_add,hp,hq,hr,zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem traceCubic_third (lam : Fin n → ℝ≥0) :
    direction (coordinateVariance lam) traceWeight
      (direction (coordinateVariance lam) traceWeight
        (direction (coordinateVariance lam) traceWeight (traceCubic n))) =
      ∑ i : Fin n, 6*(C ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ) : Poly (Coord n))^3 := by
  simp only [traceCubic,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [third_direction_product _ _ _ _ _ (direction_direction_hermitianEntry lam _ _)
    (direction_direction_hermitianEntry lam _ _) (direction_direction_hermitianEntry lam _ _),
    direction_hermitianEntry]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hj
      simp [hj,Ne.symm hj]
    · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem wick_traceCubic_third (lam : Fin n → ℝ≥0) :
    wick (coordinateVariance lam) (direction (coordinateVariance lam) traceWeight
      (direction (coordinateVariance lam) traceWeight
        (direction (coordinateVariance lam) traceWeight (traceCubic n)))) =
      6*∑ i : Fin n, ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^3 := by
  rw [traceCubic_third,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc (c : ℂ) : wick (coordinateVariance lam) (C c)=c := by
    rw [← monomial_zero',wick_monomial]
    simp [monomialWeight,moment_zero]
  rw [← map_pow,show 6*(C (((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^3) : Poly (Coord n)) =
    C (6*((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^3) by simp only [map_mul,map_ofNat],hc]

/-- The exact matrix formal series built from the independent Gaussian
coordinates of the Hermitian matrix. -/
def matrixTau (lam : Fin n → ℝ≥0) : Series :=
  wickTau (coordinateVariance lam) traceWeight (traceCubic n)

/-- The matrix obstruction for every size and every diagonal parameter,
with the third inverse trace in exactly the source normalization. -/
theorem matrix_normalized_obstruction (lam : Fin n → ℝ≥0) :
    normalizedObstruction (coordinateVariance lam) traceWeight (traceCubic n)=
      6*∑ i : Fin n, ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^3 := by
  rw [normalizedObstruction_eq,wick_traceCubic_third]

theorem matrix_not_kdv [Nonempty (Fin n)] (lam : Fin n → ℝ≥0) (h : ∀ i, 0 < lam i) :
    kdvResidual (matrixTau lam) ≠ 0 := by
  intro hz
  have he := matrix_normalized_obstruction lam
  unfold normalizedObstruction at he
  rw [← matrixTau, hz] at he
  have hzero (k : ℕ) : coefficient k 0 (0 : Series)=0 := by simp [coefficient]
  simp only [hzero,mul_zero,add_zero] at he
  have hp : 0 < ∑ i : Fin n, (((lam i)⁻¹:ℝ≥0):ℝ)^3 :=
    Finset.sum_pos (fun i _ => pow_pos (by exact_mod_cast inv_pos.mpr (h i)) _) Finset.univ_nonempty
  have hf : (∑ i : Fin n, ((((lam i)⁻¹:ℝ≥0):ℝ):ℂ)^3) ≠ 0 := by
    exact_mod_cast hp.ne'
  exact (mul_ne_zero (by norm_num) hf) he.symm

theorem matrix_equal_parameter (n : ℕ) (lam : ℝ≥0) :
    normalizedObstruction (coordinateVariance (fun _ : Fin n => lam)) traceWeight (traceCubic n)=
      (6:ℂ)*n*(((lam⁻¹:ℝ≥0):ℝ):ℂ)^3 := by
  rw [matrix_normalized_obstruction]
  simp [mul_assoc]

end

#print axioms traceCubic_third
#print axioms matrix_normalized_obstruction
#print axioms matrix_not_kdv

end KontsevichPotential
