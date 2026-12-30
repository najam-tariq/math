import NT.MathematicalPhysics.ExternalPotentials.AllExternalTimes
import NT.MathematicalPhysics.ExternalPotentials.QuinticScaling

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped NNReal BigOperators PowerSeries

noncomputable section

/-- At weight five the only additional hierarchy variable is T₅. -/
theorem oddExternalWeight_five_support (d : ℕ →₀ ℕ) (h : oddExternalWeight d≤5)
    {j : ℕ} (hj : 3≤j) : d j=0 := by
  by_contra! hd
  have hm : j ∈ d.support := Finsupp.mem_support_iff.mpr hd
  have he : (2*j+1)*d j ≤ oddExternalWeight d := by
    exact Finset.single_le_sum (f := fun i => (2*i+1)*d i) (fun _ _ => Nat.zero_le _) hm
  have hh := Nat.le_mul_of_pos_right (2*j+1) (Nat.pos_of_ne_zero hd)
  omega

theorem oddExternalWeight_five (d : ℕ →₀ ℕ) (h : oddExternalWeight d=5) :
    d=Finsupp.single 0 5 ∨ d=Finsupp.single 0 2+Finsupp.single 1 1 ∨
      d=Finsupp.single 2 1 := by
  have hh : oddExternalWeight d≤5 := h.le
  have hsub : d.support ⊆ ({0,1,2} : Finset ℕ) := by
    intro i hi
    have hi' : i<3 := by
      by_contra! he
      exact (Finsupp.mem_support_iff.mp hi) (oddExternalWeight_five_support d hh he)
    have ht : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases ht with rfl | rfl | rfl <;> simp
  have hsum : oddExternalWeight d=d 0+3*d 1+5*d 2 := by
    unfold oddExternalWeight
    calc
      _ = ∑ i ∈ ({0,1,2} : Finset ℕ), (2*i+1)*d i := by
        apply Finset.sum_subset hsub
        intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi,mul_zero]
      _ = _ := by norm_num [Finset.sum_insert,Finset.sum_pair]; omega
  have he : d=Finsupp.single 0 (d 0)+Finsupp.single 1 (d 1)+Finsupp.single 2 (d 2) := by
    ext i
    by_cases hi0 : i=0
    · subst i
      simp
    by_cases hi1 : i=1
    · subst i
      simp
    by_cases hi2 : i=2
    · subst i
      simp
    · have hpos : 3 ≤ i := by omega
      have hzero := oddExternalWeight_five_support d hh hpos
      simp [hzero,Ne.symm hi0,Ne.symm hi1,Ne.symm hi2]
  have poss : (d 0=5 ∧ d 1=0 ∧ d 2=0) ∨ (d 0=2 ∧ d 1=1 ∧ d 2=0) ∨
      (d 0=0 ∧ d 1=0 ∧ d 2=1) := by
    by_cases hz : d 2=0
    · have ht : d 1=0 ∨ d 1=1 := by omega
      rcases ht with ht | ht
      · exact Or.inl ⟨by omega,ht,hz⟩
      · exact Or.inr (Or.inl ⟨by omega,ht,hz⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  rcases poss with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · exact Or.inl (by simpa [h₀,h₁,h₂] using he)
  · exact Or.inr (Or.inl (by simpa [h₀,h₁,h₂] using he))
  · exact Or.inr (Or.inr (by simpa [h₀,h₁,h₂] using he))

/-- Exact diagonal pullback of a series in the independent variables through
weight five. The contribution of T₅ is added at the one weight it can enter. -/
def pureTimeJet (x y z : ℂ) (Z : MvPowerSeries ℕ ℂ) (k : ℕ) : ℂ :=
  coeff k (twoTimeRay x y (independentTimeSlice Z)) +
    (if k=5 then z*MvPowerSeries.coeff (Finsupp.single 2 1) Z else 0)

def pureTimeJetAt {n : ℕ} (lam : Fin n → ℝ≥0) (Z : MvPowerSeries ℕ ℂ) (k : ℕ) : ℂ :=
  pureTimeJet (-inverseTrace lam 1) (-inverseTrace lam 3/3) (-inverseTrace lam 5/5) Z k

/-- The Gaussian coefficient of external weight k. Only even powers of the
quintic survive, and their scaling assigns external weights 0,5,10,… . -/
def pureWeightTau {n : ℕ} (lam : Fin n → ℝ≥0) (u : ℂ) (k : ℕ) : ℂ :=
  if k%5=0 then u^(2*(k/5))*coeff (2*(k/5)) (quinticPotentialAt lam) else 0

def PureTauAgreement (u : ℂ) (Z : MvPowerSeries ℕ ℂ) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ≥0), (∀ i, 0<lam i) → ∀ k≤5,
    pureTimeJetAt lam Z k=pureWeightTau lam u k

private theorem inverseTrace_unit (n k : ℕ) : inverseTrace (fun _ : Fin n => 1) k=n := by
  simp [inverseTrace,inversePrecision]

private theorem pureWeightTau_zero {n : ℕ} (lam : Fin n → ℝ≥0) (u : ℂ) :
    pureWeightTau lam u 0=1 := by simp [pureWeightTau,quinticPotentialAt]

private theorem pureWeightTau_small {n : ℕ} (lam : Fin n → ℝ≥0) (u : ℂ) (k : ℕ)
    (h : 0<k ∧ k<5) : pureWeightTau lam u k=0 := by
  rw [pureWeightTau,if_neg]
  omega

private theorem pureWeightTau_five_unit (n : ℕ) (u : ℂ) :
    pureWeightTau (fun _ : Fin n => 1) u 5 =
      -(u^2/800)*(180*(n:ℂ)^5+600*(n:ℂ)^3+165*n) := by
  rw [pureWeightTau,quinticPotentialAt_identity]
  norm_num [quinticPotential,show List.replicate 2 5=[5,5] by decide,traceMoment_fifth_square,div_pow,Complex.I_sq]
  ring

private theorem pureTimeJet_five (x y z : ℂ) (Z : MvPowerSeries ℕ ℂ) :
    pureTimeJet x y z Z 5 =
      coefficient 5 0 (independentTimeSlice Z)*x^5 +
      coefficient 2 1 (independentTimeSlice Z)*x^2*y +
      z*MvPowerSeries.coeff (Finsupp.single 2 1) Z := by
  norm_num [pureTimeJet,twoTimeRay,Finset.sum_range_succ,-coefficient_independentTimeSlice]

private theorem pureTimeJet_small (x y z : ℂ) (Z : MvPowerSeries ℕ ℂ) (k : ℕ) (h : k<5) :
    pureTimeJet x y z Z k = coeff k (twoTimeRay x y (independentTimeSlice Z)) := by
  simp [pureTimeJet,show k≠5 by omega]

theorem pureJet_lower {u : ℂ} {Z : MvPowerSeries ℕ ℂ} (h : PureTauAgreement u Z) :
    let F := independentTimeSlice Z
    coefficient 0 0 F=1 ∧ coefficient 1 0 F=0 ∧ coefficient 2 0 F=0 ∧
    coefficient 3 0 F=0 ∧ coefficient 0 1 F=0 ∧ coefficient 4 0 F=0 ∧
    coefficient 1 1 F=0 := by
  dsimp only
  have H (n k : ℕ) (hk : k<5) :=
    h n (fun _ => 1) (fun _ => by norm_num) k (by omega)
  have hv (n k : ℕ) (hk : k<5) := H n k hk
  have hv' (n k : ℕ) (hk : k<5) :
      coeff k (twoTimeRay (-(n:ℂ)) (-(n:ℂ)/3) (independentTimeSlice Z)) =
        pureWeightTau (fun _ : Fin n => 1) u k := by
    simpa only [pureTimeJetAt,pureTimeJet_small _ _ _ _ _ hk,inverseTrace_unit] using hv n k hk
  have h0 := hv' 1 0 (by decide)
  have h1 := hv' 1 1 (by decide)
  have h2 := hv' 1 2 (by decide)
  have h31 := hv' 1 3 (by decide)
  have h32 := hv' 2 3 (by decide)
  have h41 := hv' 1 4 (by decide)
  have h42 := hv' 2 4 (by decide)
  rw [pureWeightTau_zero] at h0
  rw [pureWeightTau_small _ _ _ (by decide)] at h1 h2 h31 h32 h41 h42
  norm_num only [twoTimeRay,coeff_mk,Finset.sum_range_succ,Finset.sum_range_one,
    Finset.sum_range_zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.cast_ofNat,
    Nat.cast_one,pow_zero,pow_one,mul_one,one_mul,zero_add,neg_one_pow_eq_or,
    Int.reduceNeg] at h0 h1 h2 h31 h32 h41 h42
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using h0
  · linear_combination -h1
  · linear_combination h2
  · linear_combination (1/3:ℂ)*h31-(1/6:ℂ)*h32
  · linear_combination -4*h31+(1/2:ℂ)*h32
  · linear_combination (1/12:ℂ)*h42-(1/3:ℂ)*h41
  · linear_combination 4*h41-(1/4:ℂ)*h42

theorem pureJet_five_coefficients {u : ℂ} {Z : MvPowerSeries ℕ ℂ} (h : PureTauAgreement u Z) :
    coefficient 5 0 (independentTimeSlice Z) = 180*u^2/800 ∧
    coefficient 2 1 (independentTimeSlice Z) = 1800*u^2/800 ∧
    MvPowerSeries.coeff (Finsupp.single 2 1) Z = 825*u^2/800 := by
  have H (n : ℕ) := h n (fun _ => 1) (fun _ => by norm_num) 5 (by decide)
  have H' (n : ℕ) := H n
  simp only [pureTimeJetAt,pureTimeJet_five,pureWeightTau_five_unit,inverseTrace_unit] at H'
  have h1 := H' 1
  have h2 := H' 2
  have h3 := H' 3
  norm_num at h1 h2 h3
  simp only [coefficient_independentTimeSlice, Finsupp.single_zero, add_zero]
  refine ⟨?_,?_,?_⟩
  · linear_combination -(1/24:ℂ)*h1+(1/30:ℂ)*h2-(1/120:ℂ)*h3
  · linear_combination (13/8:ℂ)*h1-h2+(1/8:ℂ)*h3
  · linear_combination -(15/2:ℂ)*h1+(3/2:ℂ)*h2-(1/6:ℂ)*h3

private theorem coefficient_add_one (P Q : Series) :
    coefficient 1 0 (P+Q)=coefficient 1 0 P+coefficient 1 0 Q := by
  simp [coefficient]

private theorem coefficient_sub_one (P Q : Series) :
    coefficient 1 0 (P-Q)=coefficient 1 0 P-coefficient 1 0 Q := by
  simp [coefficient]

private theorem coefficient_mul_one (P Q : Series) :
    coefficient 1 0 (P*Q)=
      coefficient 0 0 P*coefficient 1 0 Q+coefficient 1 0 P*coefficient 0 0 Q := by
  simp only [coefficient,coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.coeff_mul]
  simp only [map_sum,map_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => constantCoeff (coeff ij.1 P)*constantCoeff (coeff ij.2 Q)) 1]
  simp [Finset.sum_range_succ]

/-- The exact pure quintic external-time obstruction in the normalized
bilinear equation; no derivative is taken along the specialization ray. -/
theorem pureJet_bilinear_residual {u : ℂ} {Z : MvPowerSeries ℕ ℂ} (h : PureTauAgreement u Z) :
    coefficient 1 0 (kdvResidual (independentTimeSlice Z))=9*u^2 := by
  obtain ⟨h00,h10,h20,h30,h01,h40,h11⟩ := pureJet_lower h
  obtain ⟨h50,h21,_⟩ := pureJet_five_coefficients h
  simp only [kdvResidual,coefficient_add_one,coefficient_sub_one,coefficient_scalar_mul_zero,
    coefficient_mul_one,coefficient_dx_zero,coefficient_dy_zero]
  norm_num [h00,h10,h20,h30,h01,h40,h11,h50,h21]
  ring

theorem conjecture31_fixed_pure_specialization_false :
    ¬ ∃ Z : MvPowerSeries ℕ ℂ, PureTauAgreement 1 Z ∧
      kdvResidual (independentTimeSlice Z)=0 := by
  rintro ⟨Z,hZ,h0⟩
  have he := pureJet_bilinear_residual hZ
  simp [h0,coefficient] at he

#print axioms conjecture31_fixed_pure_specialization_false
#print axioms oddExternalWeight_five
#print axioms pureJet_lower
#print axioms pureJet_five_coefficients

end
end KontsevichExternal
