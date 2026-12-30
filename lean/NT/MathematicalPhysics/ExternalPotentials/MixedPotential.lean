import NT.MathematicalPhysics.ExternalPotentials.FormalLog
import NT.MathematicalPhysics.ExternalPotentials.MixedMoment
import NT.MathematicalPhysics.ExternalPotentials.QuinticScaling

namespace KontsevichExternal

open KontsevichPotential MvPolynomial
open scoped NNReal PowerSeries BigOperators

noncomputable section

variable {n : ℕ}

def mixedEntry (lam : Fin n → ℝ≥0) (k b : ℕ) (a u : ℂ) : ℂ :=
  (Complex.I*a)^(k-5*b)*(Complex.I*u/20)^b *
    wick (coordinateVariance lam)
      ((linearObservable traceWeight)^(k-5*b)*(tracePower n 5)^b) /
    ((((k-5*b).factorial:ℕ):ℂ)*(b.factorial:ℂ))

/-- The normalized Gaussian partition series by external weight for
exp(i a tr X + i u tr(X⁵)/20): each even total Gaussian degree 2k has
external weight k in the inverse spectrum. -/
def mixedWeightTau (lam : Fin n → ℝ≥0) (a u : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ b ∈ Finset.range (2*k/5+1), mixedEntry lam (2*k) b a u

private theorem tracePower_eq_linear (n : ℕ) :
    tracePower n 1=linearObservable (traceWeight (n:=n)) := by
  rw [tracePower,pow_one,trace_linearObservable]

private theorem eval_tracePower (x : Coord n → ℝ) (k : ℕ) :
    eval (fun i => (x i:ℂ)) (tracePower n k)=((evaluatedHermitian n x)^k).trace := by
  rw [tracePower,AddMonoidHom.map_trace]
  change ((eval _).mapMatrix ((hermitianPoly n)^k)).trace=_
  rw [map_pow]
  rfl

/-- Each term is the exact Gaussian expectation of the stated exponential's
coefficient, with the two factorials and the normalization i/20. -/
theorem mixedEntry_integral (lam : Fin n → ℝ≥0) (k b : ℕ) (a u : ℂ) :
    mixedEntry lam k b a u =
      (Complex.I*a)^(k-5*b)*(Complex.I*u/20)^b *
      (∫ x : Coord n → ℝ,
        (evaluatedHermitian n x).trace^(k-5*b) * ((evaluatedHermitian n x)^5).trace^b
          ∂gaussianProduct (coordinateVariance lam)) /
      ((((k-5*b).factorial:ℕ):ℂ)*(b.factorial:ℂ)) := by
  simp only [mixedEntry,wick_eq_integral,map_mul,map_pow,← tracePower_eq_linear,eval_tracePower,pow_one]

private theorem mixedEntry_homogeneous (k b : ℕ) (h : 5*b≤k) :
    ((linearObservable (traceWeight (n:=n)))^(k-5*b)*(tracePower n 5)^b).IsHomogeneous k := by
  have hh := ((tracePower_homogeneous n 1).pow (k-5*b)).mul ((tracePower_homogeneous n 5).pow b)
  simpa only [tracePower_eq_linear,one_mul,Nat.sub_add_cancel h] using hh

theorem mixedEntry_odd (lam : Fin n → ℝ≥0) {k b : ℕ} (h : 5*b≤k) (ho : Odd k) (a u : ℂ) :
    mixedEntry lam k b a u=0 := by
  simp [mixedEntry,wick_odd_homogeneous _ (mixedEntry_homogeneous k b h) ho]

theorem mixedEntry_scale (lam : Fin n → ℝ≥0) (q : ℝ≥0) (k b : ℕ) (h : 5*b≤k) (a u : ℂ) :
    mixedEntry (fun i => lam i/q^2) k b a u =
      (((q:ℝ):ℂ)^k)*mixedEntry lam k b a u := by
  simp only [mixedEntry,coordinateVariance_inverse_scale,
    wick_homogeneous_coordinate_scale _ q (mixedEntry_homogeneous k b h)]
  ring

theorem mixedWeightTau_scale (lam : Fin n → ℝ≥0) (q : ℝ≥0) (a u : ℂ) :
    mixedWeightTau (fun i => lam i/q^2) a u =
      PowerSeries.rescale (((q:ℝ):ℂ)^2) (mixedWeightTau lam a u) := by
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_rescale,mixedWeightTau,PowerSeries.coeff_mk,Finset.mul_sum,← pow_mul]
  apply Finset.sum_congr rfl
  intro b hb
  exact mixedEntry_scale lam q (2*k) b (by
    have h : b ≤ 2*k/5 := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hb
    omega) a u

private theorem wick_linear_eight (w : Coord n → ℝ≥0) (t : Coord n → ℂ) :
    wick w (linearObservable t^8)=105*(variance w t)^4 := by
  norm_num [wick_linear_succ_succ w t 6,wick_linear_six]
  ring

theorem mixedWeightTau_zero (lam : Fin n → ℝ≥0) (a u : ℂ) :
    PowerSeries.coeff 0 (mixedWeightTau lam a u)=1 := by
  simp [mixedWeightTau,mixedEntry]

theorem mixedWeightTau_one (lam : Fin n → ℝ≥0) (a u : ℂ) :
    PowerSeries.coeff 1 (mixedWeightTau lam a u)=-(a^2*inverseTrace lam 1)/2 := by
  norm_num [mixedWeightTau,mixedEntry,wick_linear_two,variance_trace,mul_pow,Complex.I_sq]

theorem mixedWeightTau_two (lam : Fin n → ℝ≥0) (a u : ℂ) :
    PowerSeries.coeff 2 (mixedWeightTau lam a u)=
      (-(a^2*inverseTrace lam 1)/2)^2/2 := by
  norm_num [mixedWeightTau,mixedEntry,wick_linear_four,variance_trace,mul_pow,Complex.I_pow_four]
  ring

theorem mixedWeightTau_three (lam : Fin n → ℝ≥0) (a u : ℂ) :
    PowerSeries.coeff 3 (mixedWeightTau lam a u)=
      (-(a^2*inverseTrace lam 1)/2)^3/6 -
        a*u/20*wick (coordinateVariance lam) (linearObservable traceWeight*tracePower n 5) := by
  norm_num [mixedWeightTau,mixedEntry,wick_linear_six,variance_trace,
    Finset.sum_range_succ,mul_pow,Complex.I_pow_eq_pow_mod,Complex.I_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem mixedWeightTau_four (lam : Fin n → ℝ≥0) (a u : ℂ) :
    PowerSeries.coeff 4 (mixedWeightTau lam a u)=
      (-(a^2*inverseTrace lam 1)/2)^4/24 +
        a^3*u/120*wick (coordinateVariance lam) ((linearObservable traceWeight)^3*tracePower n 5) := by
  norm_num [mixedWeightTau,mixedEntry,wick_linear_eight,variance_trace,
    Finset.sum_range_succ,mul_pow,Complex.I_pow_eq_pow_mod,pow_one,Complex.I_pow_three]
  ring_nf
  rw [Complex.I_pow_four]
  ring

theorem mixed_freeEnergy_weight_two (lam : Fin n → ℝ≥0) (a u : ℂ) :
    PowerSeries.coeff 2 (formalLog (mixedWeightTau lam a u))=0 := by
  rw [formalLog_coeff_two _ (mixedWeightTau_zero lam a u),mixedWeightTau_one,mixedWeightTau_two]
  ring

theorem mixed_freeEnergy_weight_four (lam : Fin n → ℝ≥0) (hl : ∀ i, 0 < lam i) (a u : ℂ) :
    PowerSeries.coeff 4 (formalLog (mixedWeightTau lam a u))=
      (a^3*u/2)*inverseTrace lam 1*inverseTrace lam 3 := by
  rw [formalLog_coeff_four _ (mixedWeightTau_zero lam a u),
    mixedWeightTau_four,mixedWeightTau_three,mixedWeightTau_two,mixedWeightTau_one]
  let W := wick (coordinateVariance lam)
  let L := linearObservable (traceWeight (n:=n))
  let P := tracePower n 5
  change _ = _
  calc
    _ = (a^3*u/120)*(W (L^3*P)-3*inverseTrace lam 1*W (L*P)) := by
      dsimp [W,L,P]
      ring
    _ = _ := by rw [mixed_trace_cumulant lam hl]; ring

#print axioms mixedEntry_integral
#print axioms mixedWeightTau_scale
#print axioms mixed_freeEnergy_weight_four

end
end KontsevichExternal
