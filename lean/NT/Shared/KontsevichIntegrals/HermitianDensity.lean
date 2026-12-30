import NT.Shared.KontsevichIntegrals.Hermitian
import NT.Shared.KontsevichIntegrals.ProductDensity

namespace KontsevichPotential

open MvPolynomial Matrix ProbabilityTheory MeasureTheory
open scoped Matrix BigOperators NNReal ENNReal

noncomputable section

variable {n : ℕ}

private def splitPairs (n : ℕ) : (Fin n × Fin n) ≃ Fin n ⊕ (Upper n ⊕ Upper n) where
  toFun p :=
    if h : p.1=p.2 then .inl p.1
    else if h' : p.1<p.2 then .inr (.inl ⟨p,h'⟩)
    else .inr (.inr ⟨p.swap,lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h)⟩)
  invFun := Sum.elim (fun i => (i,i)) (Sum.elim Subtype.val (fun p => p.val.swap))
  left_inv := by
    rintro ⟨i,j⟩
    by_cases h : i=j
    · subst j
      simp
    · by_cases hi : i<j <;> simp [h,hi]
  right_inv := by
    rintro (i | ⟨p,h⟩ | ⟨p,h⟩)
    · simp
    · simp [h,h.ne]
    · simp [h.ne',h.asymm]

private theorem sum_split_pairs {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + ∑ e : Upper n, (f e.val.1 e.val.2+f e.val.2 e.val.1) := by
  let g : Fin n ⊕ (Upper n ⊕ Upper n) → R :=
    Sum.elim (fun i => f i i) (Sum.elim (fun e => f e.val.1 e.val.2) (fun e => f e.val.2 e.val.1))
  have h := Fintype.sum_equiv (splitPairs n).symm g (fun p : Fin n × Fin n => f p.1 p.2)
    (by rintro (i | i | i) <;> rfl)
  calc
    _ = ∑ p : Fin n × Fin n, f p.1 p.2 := (Fintype.sum_prod_type (fun p => f p.1 p.2)).symm
    _ = ∑ p, g p := h.symm
    _ = _ := by simp [g,Fintype.sum_sum_type,Finset.sum_add_distrib]

/-- The polynomial energy tr(X²Λ) for the positive diagonal parameter. -/
def energyTrace (lam : Fin n → ℝ≥0) : Poly (Coord n) :=
  ∑ i, ∑ j, C ((lam i:ℝ):ℂ)*hermitianEntry i j*hermitianEntry j i

theorem energyTrace_eq_trace (lam : Fin n → ℝ≥0) :
    energyTrace lam = ((hermitianPoly n * hermitianPoly n) *
      diagonal (fun i => C ((lam i:ℝ):ℂ))).trace := by
  simp only [energyTrace,Matrix.trace,Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_mul]
  simp only [hermitianPoly,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem conjugate_entry_pair (e : Upper n) :
    hermitianEntry e.val.1 e.val.2*hermitianEntry e.val.2 e.val.1 =
      (realVar e)^2+(imagVar e)^2 := by
  rw [hermitianEntry_upper e.property,hermitianEntry_lower e.property]
  calc
    _ = (realVar e)^2-(C Complex.I)^2*(imagVar e)^2 := by ring
    _ = _ := by rw [← map_pow,Complex.I_sq,map_neg,map_one]; ring

/-- In independent real upper-triangular coordinates the energy is the
sum of squares with precisions λᵢ and λᵢ+λⱼ. -/
theorem energyTrace_coordinates (lam : Fin n → ℝ≥0) :
    energyTrace lam = ∑ c : Coord n, C ((coordinatePrecision lam c : ℝ):ℂ)*X c^2 := by
  rw [energyTrace,sum_split_pairs]
  simp only [Fintype.sum_sum_type,coordinatePrecision,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [hermitianEntry_diag,diagVar]
    ring
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    -- Inspect the two real coordinates of the one upper-triangular entry.
    have hr : (∑ b : Bool, C (((lam e.val.1+lam e.val.2 : ℝ≥0):ℝ):ℂ) *
        (X (Sum.inr (e,b)) : Poly (Coord n))^2) =
        C (((lam e.val.1+lam e.val.2 : ℝ≥0):ℝ):ℂ)*((realVar e)^2+(imagVar e)^2) := by
      rw [Fintype.sum_bool]
      unfold realVar imagVar
      ring
    rw [hr]
    rw [mul_assoc,mul_assoc,conjugate_entry_pair,
      mul_comm (hermitianEntry e.val.2 e.val.1) (hermitianEntry e.val.1 e.val.2),conjugate_entry_pair]
    simp only [NNReal.coe_add,Complex.ofReal_add,map_add]
    ring

def evaluatedHermitian (n : ℕ) (x : Coord n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (eval (fun c => (x c : ℂ))).mapMatrix (hermitianPoly n)

theorem evaluatedHermitian_energy (lam : Fin n → ℝ≥0) (x : Coord n → ℝ) :
    ((evaluatedHermitian n x * evaluatedHermitian n x) *
      diagonal (fun i => ((lam i:ℝ):ℂ))).trace =
      ((∑ c, (coordinatePrecision lam c:ℝ)*(x c)^2 : ℝ):ℂ) := by
  let E := eval (fun c : Coord n => (x c : ℂ))
  have hdiag : E.mapMatrix (diagonal (fun i => C ((lam i:ℝ):ℂ))) =
      diagonal (fun i => ((lam i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [E,h]
  calc
    _ = E (energyTrace lam) := by
      rw [energyTrace_eq_trace,AddMonoidHom.map_trace]
      change _ = (E.mapMatrix ((hermitianPoly n * hermitianPoly n) *
        diagonal (fun i => C ((lam i:ℝ):ℂ)))).trace
      rw [map_mul,map_mul,hdiag]
      rfl
    _ = _ := by
      rw [energyTrace_coordinates,map_sum]
      push_cast
      simp [E]

theorem coordinatePrecision_pos {lam : Fin n → ℝ≥0} (hl : ∀ i, 0 < lam i) (c : Coord n) :
    0 < coordinatePrecision lam c := by
  rcases c with i | ⟨e,b⟩
  · exact hl i
  · exact add_pos (hl e.val.1) (hl e.val.2)

def normalizingFactor (lam : Fin n → ℝ≥0) : ℝ :=
  ∏ c, (Real.sqrt (2*Real.pi*(coordinateVariance lam c:ℝ)))⁻¹

theorem productPDF_energy {lam : Fin n → ℝ≥0} (hl : ∀ i, 0 < lam i) (x : Coord n → ℝ) :
    productPDF (coordinateVariance lam) x = normalizingFactor lam *
      Real.exp (-((evaluatedHermitian n x * evaluatedHermitian n x) *
        diagonal (fun i => ((lam i:ℝ):ℂ))).trace.re/2) := by
  rw [evaluatedHermitian_energy,Complex.ofReal_re]
  unfold productPDF normalizingFactor
  simp only [gaussianPDFReal,sub_zero,Finset.prod_mul_distrib]
  rw [← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  have hp : (coordinatePrecision lam c:ℝ) ≠ 0 := by
    exact_mod_cast (coordinatePrecision_pos hl c).ne'
  simp only [coordinateVariance,NNReal.coe_inv]
  field_simp [hp]

/-- The independent-coordinate law is the normalized Gaussian with density
proportional to exp(−tr(X²Λ)/2), in the real coordinates used for Hermitian matrices. -/
theorem hermitian_gaussian_density {lam : Fin n → ℝ≥0} (hl : ∀ i, 0 < lam i) :
    gaussianProduct (coordinateVariance lam) = (volume : Measure (Coord n → ℝ)).withDensity
      (fun x => ENNReal.ofReal (normalizingFactor lam *
        Real.exp (-((evaluatedHermitian n x * evaluatedHermitian n x) *
          diagonal (fun i => ((lam i:ℝ):ℂ))).trace.re/2))) := by
  rw [gaussianProduct,gaussianProduct_eq_withDensity (coordinateVariance lam) (fun i =>
    inv_ne_zero (coordinatePrecision_pos hl i).ne')]
  simp_rw [productPDF_energy hl]

end

#print axioms evaluatedHermitian_energy
#print axioms hermitian_gaussian_density

end KontsevichPotential
