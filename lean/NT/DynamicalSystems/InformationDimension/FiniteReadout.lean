import NT.DynamicalSystems.InformationDimension.CellError

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
  [MeasurableSingletonClass J] [DecidableEq J]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {label : Ω → J}

def fiber (label : Ω → J) (j : J) : Set Ω := label ⁻¹' {j}

omit [DecidableEq J] in
theorem finite_readout_mass (hm : Measurable label) (T : Finset J) :
    μ.real (label ⁻¹' (T : Set J)) = ∑ j ∈ T, μ.real (fiber label j) := by
  have hu : label ⁻¹' (T : Set J) = ⋃ j ∈ T, fiber label j := by
    ext x
    simp [fiber]
  have hd : (T : Set J).PairwiseDisjoint (fiber label) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun x hx hy => hab (hx.symm.trans hy))
  rw [hu,measureReal_def,measure_biUnion_finset hd (fun _ _ => hm (MeasurableSet.singleton _)),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

open scoped Classical in
def positiveCells (T : Finset J) : Finset J :=
  T.filter (fun j => 0 < μ.real (fiber label j))

open scoped Classical in
omit [DecidableEq J] in
theorem positiveCells_sum (hm : Measurable label) (T : Finset J)
    (hT : ∀ᵐ x ∂μ, label x ∈ T) :
    (∑ j ∈ positiveCells μ (label := label) T, μ.real (fiber label j)) = 1 := by
  have he : label ⁻¹' (T : Set J) =ᵐ[μ] univ :=
    hT.mono (fun x hx => propext (show (x ∈ label ⁻¹' (T : Set J)) ↔ x ∈ univ from by simp [hx]))
  have hμ : μ.real (label ⁻¹' (T : Set J)) = 1 := by
    rw [measureReal_def,measure_congr he,measure_univ,ENNReal.toReal_one]
  rw [finite_readout_mass μ hm] at hμ
  classical
  rw [positiveCells,Finset.sum_filter]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans hμ
  split_ifs with h
  · rfl
  · exact le_antisymm measureReal_nonneg (le_of_not_gt h)

open scoped Classical in
def finiteCellLaw (hm : Measurable label) {ε K₀ K₁ : ℝ} (hε : 0<ε) (hK : 1≤K₀)
    (T : Finset J) (hcount : (T.card:ℝ) ≤ K₁/ε)
    (hT : ∀ᵐ x ∂μ, label x ∈ T)
    (hbound : ∀ j, μ.real (fiber label j) ≤ K₀*ε) :
    CellLaw (↥(positiveCells μ (label := label) T)) ε K₀ K₁ where
  eps_pos := hε
  maxMass := hK
  countBound := by
    simp only [Fintype.card_coe]
    exact (by exact_mod_cast Finset.card_filter_le _ _ :
      ((positiveCells μ (label := label) T).card:ℝ) ≤ T.card).trans hcount
  weight j := μ.real (fiber label j)
  weight_pos j := (Finset.mem_filter.mp j.property).2
  weight_le j := hbound j
  sum_weight := by
    have hs := positiveCells_sum μ hm T hT
    rw [← Finset.sum_attach] at hs
    simpa only [Finset.attach_eq_univ] using hs

/-- A real observable taking one finite value on each fiber has the same
integral as the finite sum against the exact probabilities of the fibers. -/
theorem finite_readout_integral (hm : Measurable label) (T : Finset J)
    (hT : ∀ᵐ x ∂μ, label x ∈ T) (g : J → ℝ) :
    (∫ x, g (label x) ∂μ) = ∑ j ∈ T, μ.real (fiber label j) * g j := by
  classical
  have he : (fun x => g (label x)) =ᵐ[μ]
      fun x => ∑ j ∈ T, (fiber label j).indicator (fun _ => g j) x := by
    filter_upwards [hT] with x hx
    simp_rw [Set.indicator_apply, fiber, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single (label x)
      (fun b _ h => by simp [Ne.symm h]) (fun h => (h hx).elim)]
    simp
  rw [integral_congr_ae he,integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have hj : MeasurableSet (fiber label j) := hm (MeasurableSet.singleton j)
    rw [integral_indicator hj,setIntegral_const]
    rfl
  · exact fun j _ => (integrable_const (g j)).indicator (hm (MeasurableSet.singleton j))

open scoped Classical in
omit [DecidableEq J] in
/-- The probability of a set of label values is the finite sum of the
fiber probabilities over supported labels in that set. -/
theorem finite_readout_event (hm : Measurable label) (T : Finset J)
    (hT : ∀ᵐ x ∂μ, label x ∈ T) (U : Set J) :
    μ.real (label ⁻¹' U) = ∑ j ∈ T.filter (fun j => j ∈ U), μ.real (fiber label j) := by
  classical
  have he : label ⁻¹' U =ᵐ[μ] label ⁻¹' (↑(T.filter (fun j => j ∈ U)) : Set J) :=
    hT.mono (fun x hx => propext (show (x ∈ label ⁻¹' U) ↔
      x ∈ label ⁻¹' (↑(T.filter (fun j => j ∈ U)) : Set J) from by simp [hx]))
  rw [measureReal_def,measure_congr he,← measureReal_def]
  exact finite_readout_mass μ hm _

omit [DecidableEq J] in
theorem positiveCells_ae (hm : Measurable label) (T : Finset J)
    (hT : ∀ᵐ x ∂μ, label x ∈ T) :
    ∀ᵐ x ∂μ, label x ∈ positiveCells μ (label := label) T := by
  let S := positiveCells μ (label := label) T
  have h : μ.real (label ⁻¹' (S : Set J)) = 1 :=
    (finite_readout_mass μ hm S).trans (positiveCells_sum μ hm T hT)
  have he : μ (label ⁻¹' (S : Set J)) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    change ENNReal.ofReal (μ.real (label ⁻¹' (S : Set J))) = 1
    simp [h]
  apply ae_iff.mpr
  change μ (label ⁻¹' (S : Set J))ᶜ = 0
  rw [measure_compl (hm S.finite_toSet.measurableSet) (measure_ne_top _ _), measure_univ, he, tsub_self]

open scoped Classical in
omit [DecidableEq J] in
theorem finite_readout_event_subtype (hm : Measurable label) (T : Finset J)
    (hT : ∀ᵐ x ∂μ, label x ∈ T) (U : Set J) :
    μ.real (label ⁻¹' U) =
      ∑ j : ↥T, if (j:J) ∈ U then μ.real (fiber label j) else 0 := by
  have hh := finite_readout_event μ hm T hT U
  rw [Finset.sum_filter,← Finset.sum_attach] at hh
  simpa only [Finset.attach_eq_univ] using hh

theorem finite_readout_integral_subtype (hm : Measurable label) (T : Finset J)
    (hT : ∀ᵐ x ∂μ, label x ∈ T) (g : J → ℝ) :
    (∫ x, g (label x) ∂μ) = ∑ j : ↥T, μ.real (fiber label j) * g j := by
  have hh := finite_readout_integral μ hm T hT g
  rw [← Finset.sum_attach] at hh
  simpa only [Finset.attach_eq_univ] using hh

#print axioms finiteCellLaw
#print axioms finite_readout_integral

end
end FOY
