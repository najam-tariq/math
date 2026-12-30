import NT.StatisticsAndLearning.AdaBoost.Approximation

open Finset Filter Set MeasureTheory
open scoped BigOperators Topology

namespace Breiman

abbrev State := Training → ℝ
abbrev Phases := Label × Label

noncomputable def phaseState (x : Phases) : State := limitState x.1 x.2

theorem limitLocal_injective : Function.Injective limitLocal := by
  intro a b h
  by_contra hn
  have hsum := congrArg (fun w : Item → ℝ => ∑ i : Item, if group i=some a then w i else 0) h
  change (∑ i : Item, if group i=some a then limitLocal a i else 0) =
    ∑ i : Item, if group i=some a then limitLocal b i else 0 at hsum
  unfold limitLocal at hsum
  rw [weighted_groups,weighted_groups] at hsum
  change orderedMass a pStar (1/2-pStar) a = orderedMass b pStar (1/2-pStar) a at hsum
  rw [orderedMass_zero] at hsum
  exact (limitGroup_strict b hn).ne hsum

theorem marginal_limit_state (a b : Label) (side : Bool) :
    marginal (limitState a b) side = limitLocal (if side then b else a) := by
  funext i
  cases side
  · simp only [marginal,Bool.false_eq_true,if_false,limitState,← Finset.mul_sum,limitLocal_sum,mul_one]
  · simp only [marginal,if_true,limitState,← Finset.sum_mul,limitLocal_sum,one_mul]

theorem phaseState_injective : Function.Injective phaseState := by
  intro a b h
  apply Prod.ext
  · apply limitLocal_injective
    simpa only [phaseState,marginal_limit_state,Bool.false_eq_true,if_false] using
      congrArg (fun x => marginal x false) h
  · apply limitLocal_injective
    simpa only [phaseState,marginal_limit_state,if_true] using
      congrArg (fun x => marginal x true) h

noncomputable def supportProbe (w : State) : ℝ :=
  ∏ q : Phases, min 1 (dist w (phaseState q))

theorem supportProbe_continuous : Continuous supportProbe := by
  unfold supportProbe
  apply continuous_finset_prod
  intro q _
  exact continuous_const.min (continuous_id.dist continuous_const)

theorem supportProbe_bounds (w : State) : 0 ≤ supportProbe w ∧ supportProbe w ≤ 1 := by
  unfold supportProbe
  exact ⟨prod_nonneg (fun _ _ => le_min zero_le_one dist_nonneg),
    prod_le_one (fun _ _ => le_min zero_le_one dist_nonneg) (fun _ _ => min_le_left _ _)⟩

theorem supportProbe_zero_iff (w : State) : supportProbe w = 0 ↔ w ∈ Set.range phaseState := by
  classical
  unfold supportProbe
  rw [Finset.prod_eq_zero_iff]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨q,_,h⟩
    have hh : dist w (phaseState q)=0 := by
      by_contra hh
      exact (ne_of_gt (lt_min zero_lt_one (lt_of_le_of_ne dist_nonneg (Ne.symm hh)))) h
    exact ⟨q,(dist_eq_zero.mp hh).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q,Finset.mem_univ _,by simp⟩

abbrev Off := {q : Phases // q.1 ≠ q.2}

noncomputable def offProbe (w : State) : ℝ :=
  ∏ q : Off, min 1 (dist w (phaseState q.val))

theorem offProbe_nonneg (w : State) : 0 ≤ offProbe w :=
  prod_nonneg fun _ _ => le_min zero_le_one dist_nonneg

theorem offProbe_diag_pos (j : Label) : 0 < offProbe (phaseState (j,j)) := by
  apply prod_pos
  intro q _
  apply lt_min zero_lt_one
  apply dist_pos.mpr
  intro he
  have ht := phaseState_injective he
  exact q.property ((congrArg Prod.fst ht).symm.trans (congrArg Prod.snd ht))

noncomputable def diagnosticFloor : ℝ :=
  ((Finset.univ : Finset Label).image (fun j => offProbe (phaseState (j,j)))).min' (univ_nonempty.image _)

theorem diagnosticFloor_pos : 0 < diagnosticFloor := by
  classical
  obtain ⟨j,_,hj⟩ := mem_image.mp (min'_mem
    (univ.image (fun j : Label => offProbe (phaseState (j,j)))) (univ_nonempty.image _))
  change offProbe (phaseState (j,j)) = diagnosticFloor at hj
  rw [← hj]
  exact offProbe_diag_pos j

noncomputable def diagonalProbe (w : State) : ℝ := min 1 (offProbe w/diagnosticFloor)

theorem diagonalProbe_continuous : Continuous diagonalProbe := by
  apply continuous_const.min
  apply Continuous.div_const
  unfold offProbe
  apply continuous_finset_prod
  intro q _
  exact continuous_const.min (continuous_id.dist continuous_const)

theorem diagonalProbe_bounds (w : State) : 0 ≤ diagonalProbe w ∧ diagonalProbe w ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (offProbe_nonneg w) diagnosticFloor_pos.le),min_le_left _ _⟩

theorem diagonalProbe_phase (a b : Label) :
    diagonalProbe (phaseState (a,b)) = if a=b then 1 else 0 := by
  classical
  unfold diagonalProbe
  by_cases h : a=b
  · subst b
    have hm : diagnosticFloor ≤ offProbe (phaseState (a,a)) :=
      min'_le _ _ (mem_image_of_mem (fun j : Label => offProbe (phaseState (j,j))) (mem_univ a))
    rw [if_pos rfl,min_eq_left]
    exact (le_div_iff₀ diagnosticFloor_pos).mpr (by simpa using hm)
  · have hp : offProbe (phaseState (a,b))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨(a,b),h⟩ : Off))
      simp
    simp [h,hp]

noncomputable def average (f : State → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, f (trajectory t)

noncomputable def idealAverage (f : State → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, f (ideal t)

theorem support_average_zero : Tendsto (average supportProbe) atTop (𝓝 0) := by
  have h := phase_test_average_error supportProbe supportProbe_continuous
  have he (n : ℕ) : supportProbe (ideal n)=0 :=
    (supportProbe_zero_iff _).mpr ⟨phasePair n,rfl⟩
  simpa only [he,Finset.sum_const_zero,mul_zero,sub_zero,average] using h

theorem diag_ideal_even (k : ℕ) : diagonalProbe (ideal (2*k))=1 := by
  rw [ideal_even,show limitState (phase k) (phase k) = phaseState (phase k,phase k) from rfl,
    diagonalProbe_phase,if_pos rfl]

theorem diag_ideal_odd (k : ℕ) : diagonalProbe (ideal (2*k+1))=0 := by
  have he : phase k ≠ phase (k+1) := by rw [phase_next]; exact (phase_distinct _).1
  rw [ideal_odd]
  cases ht : tag (spectator k)
  · simp only [ht,Bool.false_eq_true,if_false]
    exact (diagonalProbe_phase _ _).trans (if_neg he)
  · simp only [ht,if_true]
    exact (diagonalProbe_phase _ _).trans (if_neg he.symm)

theorem diag_sum_even (k : ℕ) : (∑ n ∈ range (2*k), diagonalProbe (ideal n)) = (k : ℝ) := by
  rw [sum_double]
  simp [diag_ideal_even,diag_ideal_odd,nsmul_eq_mul]

theorem diag_ideal_limit : Tendsto (idealAverage diagonalProbe) atTop (𝓝 (1/2 : ℝ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr : Tendsto (fun n : ℕ => (1 : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk₀ : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : ((n : ℝ)/2) ≤ (∑ j ∈ range n, diagonalProbe (ideal j)) ∧
      (∑ j ∈ range n, diagonalProbe (ideal j)) ≤ ((n : ℝ)/2)+1 := by
    let k := n/2
    rcases hk₀ with he | ho
    · rw [he,diag_sum_even]
      push_cast
      constructor <;> ring_nf <;> linarith
    · rw [ho,sum_range_succ,diag_sum_even,diag_ideal_even]
      push_cast
      constructor <;> linarith
  unfold idealAverage
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> field_simp [hp.ne'] <;> linarith [hsum.1,hsum.2]

theorem diag_average_limit : Tendsto (average diagonalProbe) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (phase_test_average_error diagonalProbe diagonalProbe_continuous).add diag_ideal_limit
  simp only [idealAverage,sub_add_cancel,zero_add] at h
  exact h

/-- Necessary test-function convergence for a weak subsequential empirical
limit. Using only continuous tests in [-1,1] suffices for the obstruction. -/
def EmpiricalLimit (μ : Measure State) (s : ℕ → ℕ) : Prop :=
  Tendsto s atTop atTop ∧ ∀ f : State → ℝ, Continuous f → (∀ w, |f w| ≤ 1) →
    Tendsto (fun n => average f (s n)) atTop (𝓝 (∫ w, f w ∂μ))

theorem limit_supported {μ : Measure State} [IsProbabilityMeasure μ] {s : ℕ → ℕ}
    (h : EmpiricalLimit μ s) : ∀ᵐ w ∂μ, w ∈ Set.range phaseState := by
  have hb (w : State) : |supportProbe w| ≤ 1 := by
    rw [abs_of_nonneg (supportProbe_bounds w).1]
    exact (supportProbe_bounds w).2
  have he : (∫ w, supportProbe w ∂μ) = 0 :=
    tendsto_nhds_unique (h.2 _ supportProbe_continuous hb) (support_average_zero.comp h.1)
  have hs : Integrable supportProbe μ := Integrable.of_bound supportProbe_continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w)
  have ha := (integral_eq_zero_iff_of_nonneg (fun w => (supportProbe_bounds w).1) hs).mp he
  exact ha.mono fun _ hw => (supportProbe_zero_iff _).mp hw

theorem no_invariant_empirical_limit {μ : Measure State} [IsProbabilityMeasure μ] {s : ℕ → ℕ}
    (h : EmpiricalLimit μ s) : ¬ MeasurePreserving step μ μ := by
  intro hi
  have hb (w : State) : |diagonalProbe w| ≤ 1 := by
    rw [abs_of_nonneg (diagonalProbe_bounds w).1]
    exact (diagonalProbe_bounds w).2
  have hv : (∫ w, diagonalProbe w ∂μ) = 1/2 :=
    tendsto_nhds_unique (h.2 _ diagonalProbe_continuous hb) (diag_average_limit.comp h.1)
  have hfi : Integrable diagonalProbe μ := Integrable.of_bound diagonalProbe_continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w)
  have hmeas₁ : Measurable (fun x => diagonalProbe (step x)) := diagonalProbe_continuous.measurable.comp hi.measurable
  have hmeas₂ : Measurable (fun x => diagonalProbe (step (step x))) := hmeas₁.comp hi.measurable
  have hg : Integrable (fun w => diagonalProbe (step w)) μ :=
    Integrable.of_bound hmeas₁.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hb _)
  have hh : Integrable (fun w => diagonalProbe (step (step w))) μ :=
    Integrable.of_bound hmeas₂.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hb _)
  have hcomp : (∫ w, diagonalProbe (step w) ∂μ) = ∫ w, diagonalProbe w ∂μ := by
    conv_rhs => rw [← hi.map_eq]
    exact (integral_map hi.measurable.aemeasurable diagonalProbe_continuous.aestronglyMeasurable).symm
  have hcomp₂ : (∫ w, diagonalProbe (step (step w)) ∂μ) = ∫ w, diagonalProbe w ∂μ := by
    trans (∫ w, diagonalProbe (step w) ∂μ)
    · conv_rhs => rw [← hi.map_eq]
      exact (integral_map hi.measurable.aemeasurable hmeas₁.aestronglyMeasurable).symm
    · exact hcomp
  have hfinite : ∀ a b : Label, (if a=b then 1 else 0) + (if a+1=b then 1 else 0) +
      (if a+1+1=b then 1 else 0) = (1 : ℕ) := by decide
  have hsum : ∀ᵐ w ∂μ, diagonalProbe w + diagonalProbe (step w) +
      diagonalProbe (step (step w)) = 1 := by
    filter_upwards [limit_supported h] with w hw
    obtain ⟨⟨a,b⟩,rfl⟩ := hw
    simp only [phaseState,boundary_step]
    change diagonalProbe (phaseState (a,b)) + diagonalProbe (phaseState (a+1,b)) +
      diagonalProbe (phaseState (a+1+1,b)) = 1
    simp only [diagonalProbe_phase]
    exact_mod_cast hfinite a b
  have ht : (∫ w, (diagonalProbe w + diagonalProbe (step w)) +
      diagonalProbe (step (step w)) ∂μ) = 1 := by
    calc
      _ = ∫ _ : State, (1 : ℝ) ∂μ := integral_congr_ae hsum
      _ = _ := by simp
  have he := integral_add (hfi.add hg) hh
  change (∫ w, (diagonalProbe w+diagonalProbe (step w))+diagonalProbe (step (step w)) ∂μ) = _ at he
  rw [he] at ht
  change (∫ w, diagonalProbe w+diagonalProbe (step w) ∂μ) +
    (∫ w, diagonalProbe (step (step w)) ∂μ) = 1 at ht
  rw [integral_add hfi hg,hcomp,hcomp₂,hv] at ht
  linarith

#print axioms no_invariant_empirical_limit

end Breiman
