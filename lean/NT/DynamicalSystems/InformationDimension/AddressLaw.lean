import NT.DynamicalSystems.InformationDimension.Rates

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace FOY
noncomputable section

/-- One-sided stable addresses; the first symbol selects the outermost contraction. -/
abbrev Address := ℕ → Bool

namespace Params

def bitMass (P : Params) : PMF Bool :=
  PMF.bernoulli ⟨P.p,P.p_pos.le⟩ (by exact P.p_lt_one.le)

def addressLaw (P : Params) : Measure Address :=
  infinitePi (fun _ : ℕ => P.bitMass.toMeasure)

instance (P : Params) : IsProbabilityMeasure P.addressLaw :=
  inferInstanceAs (IsProbabilityMeasure (infinitePi (fun _ : ℕ => P.bitMass.toMeasure)))

theorem bit_singleton_real (P : Params) (b : Bool) :
    P.bitMass.toMeasure.real {b} = cond b P.p (1-P.p) := by
  let a : ℝ≥0 := ⟨P.p,P.p_pos.le⟩
  have ha : a ≤ 1 := P.p_lt_one.le
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change (PMF.bernoulli a ha b).toReal = _
  cases b
  · simp only [PMF.bernoulli_apply,Bool.cond_false]
    change ((1-a : ℝ≥0):ℝ) = _
    rw [NNReal.coe_sub ha]
    rfl
  · simp [a]

theorem bit_average (P : Params) (f : Bool → ℝ) :
    (∫ b, f b ∂P.bitMass.toMeasure) = (1-P.p)*f false+P.p*f true := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp_rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), ← measureReal_def,
    P.bit_singleton_real]
  simp [add_comm]

theorem coord_average (P : Params) (i : ℕ) (f : Bool → ℝ) :
    (∫ x, f (x i) ∂P.addressLaw) = (1-P.p)*f false+P.p*f true := by
  change (∫ x, f (x i) ∂infinitePi (fun _ : ℕ => P.bitMass.toMeasure)) = _
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete : Measurable f).aestronglyMeasurable, infinitePi_map_eval]
  exact P.bit_average f

theorem coord_independent (P : Params) :
    iIndepFun (fun (i : ℕ) (x : Address) => x i) P.addressLaw :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

def cost (P : Params) (b : Bool) : ℝ := cond b P.a₁ P.a₀
def info (P : Params) (b : Bool) : ℝ := cond b P.b₁ P.b₀
def centered (P : Params) (b : Bool) : ℝ := P.info b - P.h*P.cost b

theorem cost_average (P : Params) (i : ℕ) :
    (∫ x, P.cost (x i) ∂P.addressLaw) = P.A := by
  rw [P.coord_average]
  change (1-P.p)*P.a₀+P.p*P.a₁ = P.a P.p
  rw [P.a_mix]

theorem centered_eq (P : Params) (z : Bool) :
    P.centered z = P.K * (cond z 1 0 - P.p) := by
  have hh : P.h*P.A=P.B := div_mul_cancel₀ _ P.A_pos.ne'
  change P.h*P.a P.p = P.b P.p at hh
  simp only [a,b,d,e] at hh
  cases z <;> simp only [centered, cost, info, K, d, e, Bool.cond_false, Bool.cond_true] <;>
    linarith only [hh]

theorem centered_average (P : Params) (i : ℕ) :
    (∫ x, P.centered (x i) ∂P.addressLaw) = 0 := by
  rw [P.coord_average, P.centered_eq false, P.centered_eq true]
  simp only [Bool.cond_false, Bool.cond_true]
  ring

theorem centered_square_average (P : Params) (i : ℕ) :
    (∫ x, (P.centered (x i))^2 ∂P.addressLaw) = P.v*P.K^2 := by
  rw [P.coord_average (f := fun b => (P.centered b)^2)]
  simp only [P.centered_eq, Bool.cond_false, Bool.cond_true, v]
  ring

end Params

/-- A real random variable determined by the first `n` address digits. -/
def UsesPast (n : ℕ) (f : Address → ℝ) : Prop :=
  ∀ x y, (∀ i<n, x i = y i) → f x = f y

namespace UsesPast

theorem mono {m n : ℕ} (hmn : m ≤ n) {f : Address → ℝ} (h : UsesPast m f) :
    UsesPast n f := fun x y he => h x y (fun i hi => he i (hi.trans_le hmn))

theorem factor {n : ℕ} {f : Address → ℝ} (hf : UsesPast n f) :
    ∃ g : (↥(Finset.range n) → Bool) → ℝ,
      ∀ x, f x = g (fun i => x i) := by
  refine ⟨fun a => f (fun i => if h : i < n then a ⟨i,Finset.mem_range.mpr h⟩ else false),?_⟩
  intro x
  apply hf
  intro i hi
  simp [hi]

theorem measurable {n : ℕ} {f : Address → ℝ} (hf : UsesPast n f) : Measurable f := by
  obtain ⟨g,hg⟩ := hf.factor
  rw [funext hg]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)

theorem memLp {n : ℕ} {f : Address → ℝ} (hf : UsesPast n f) (μ : Measure Address)
    [IsFiniteMeasure μ] (q : ℝ≥0∞) : MemLp f q μ := by
  obtain ⟨g,hg⟩ := hf.factor
  obtain ⟨C,hC⟩ := (Set.finite_range (fun a => ‖g a‖)).bddAbove
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [hg]; exact hC (Set.mem_range_self _))

theorem observable_indep {P : Params} {n : ℕ} {f : Address → ℝ} (hf : UsesPast n f)
    (g : Bool → ℝ) :
    IndepFun f (fun x => g (x n)) P.addressLaw := by
  obtain ⟨φ,hφ⟩ := hf.factor
  let pick : (({n} : Finset ℕ) → Bool) → ℝ := fun b => g (b ⟨n,by simp⟩)
  have hd : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
  have hi := iIndepFun.indepFun_finset _ _ hd P.coord_independent
    (fun i => measurable_pi_apply i)
  have hc := hi.comp (φ := φ) (ψ := pick) Measurable.of_discrete Measurable.of_discrete
  rw [funext hφ]
  exact hc

theorem integrate_mul_current {P : Params} {n : ℕ} {f : Address → ℝ} (hf : UsesPast n f)
    (g : Bool → ℝ) :
    (∫ x, f x*g (x n) ∂P.addressLaw) =
      (∫ x, f x ∂P.addressLaw)*((1-P.p)*g false+P.p*g true) := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral (hf.observable_indep g)
    hf.measurable.aestronglyMeasurable
    ((Measurable.of_discrete : Measurable g).comp (measurable_pi_apply n)).aestronglyMeasurable,
    P.coord_average]

end UsesPast
end
end FOY
