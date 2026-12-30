import NT.MathematicalPhysics.ExternalPotentials.PureIndependentJet

namespace KontsevichExternal

open scoped BigOperators

noncomputable section

theorem oddExternalWeight_add (a b : ℕ →₀ ℕ) :
    oddExternalWeight (a+b)=oddExternalWeight a+oddExternalWeight b := by
  change (a+b).sum (fun i k => (2*i+1)*k)=
    a.sum (fun i k => (2*i+1)*k)+b.sum (fun i k => (2*i+1)*k)
  exact Finsupp.sum_add_index' (fun i => mul_zero _) (fun i k l => mul_add _ _ _)

def VanishesBelow (Z : MvPowerSeries ℕ ℂ) (k : ℕ) : Prop :=
  ∀ d : ℕ →₀ ℕ, oddExternalWeight d<k → MvPowerSeries.coeff d Z=0

theorem VanishesBelow.mul {P Q : MvPowerSeries ℕ ℂ} {a b : ℕ}
    (hP : VanishesBelow P a) (hQ : VanishesBelow Q b) :
    VanishesBelow (P*Q) (a+b) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  have he' : oddExternalWeight p.1+oddExternalWeight p.2=oddExternalWeight d := by
    rw [← oddExternalWeight_add,he]
  by_cases h : oddExternalWeight p.1<a
  · rw [hP _ h,zero_mul]
  · rw [hQ _ (by omega),mul_zero]

theorem VanishesBelow.pow {P : MvPowerSeries ℕ ℂ} {a : ℕ}
    (hP : VanishesBelow P a) (r : ℕ) : VanishesBelow (P^r) (r*a) := by
  induction r with
  | zero => intro d hd; omega
  | succ r ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hP

/-- The formal logarithm of a normalized tau series, written with a finite
coefficient sum. The positive external weights bound the powers which
can contribute to each coefficient. -/
def oddFormalLog (Z : MvPowerSeries ℕ ℂ) : MvPowerSeries ℕ ℂ := fun d =>
  ∑ j ∈ Finset.range (oddExternalWeight d),
    (-1:ℂ)^j*MvPowerSeries.coeff d ((Z-1)^(j+1))/((j+1:ℕ):ℂ)

theorem oddFormalLog_coeff_through_five {Z : MvPowerSeries ℕ ℂ}
    (hZ : VanishesBelow (Z-1) 5) (d : ℕ →₀ ℕ) (hd : oddExternalWeight d≤5) :
    MvPowerSeries.coeff d (oddFormalLog Z) = MvPowerSeries.coeff d (Z-1) := by
  rw [MvPowerSeries.coeff_apply,oddFormalLog]
  by_cases h : oddExternalWeight d=0
  · simp [h,hZ d (by omega)]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero h))]
    · simp
    · intro j _ hj
      have hp := hZ.pow (j+1) d (by omega)
      rw [hp,mul_zero,zero_div]

#print axioms oddFormalLog_coeff_through_five

end
end KontsevichExternal
