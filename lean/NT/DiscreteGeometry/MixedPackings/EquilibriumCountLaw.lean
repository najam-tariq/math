import NT.DiscreteGeometry.MixedPackings.CountVariance

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace TSStack
noncomputable section
open Stacking

def bitGap (b : Bool) : Gap := cond b Gap.tetra Gap.ortho

theorem bitGap_height_bounds (b : Bool) : 1 ≤ (bitGap b).height ∧ (bitGap b).height ≤ maxHeight :=
  (bitGap b).height_bounds

/-- At an equilibrium observation time, the gap containing the origin
is selected proportionally to its length. The other gaps remain fair. -/
def crossingProbability : ℝ≥0 :=
  ⟨maxHeight/(1+maxHeight),div_nonneg maxHeight_pos.le (by linarith only [maxHeight_pos])⟩

theorem crossingProbability_le_one : crossingProbability ≤ 1 := by
  change maxHeight/(1+maxHeight) ≤ (1:ℝ)
  apply (div_le_iff₀ (by linarith only [maxHeight_pos])).mpr
  linarith only []

def crossingMass : PMF Bool := PMF.bernoulli crossingProbability crossingProbability_le_one

def crossingLaw : Measure Bool := crossingMass.toMeasure

instance : IsProbabilityMeasure crossingLaw :=
  inferInstanceAs (IsProbabilityMeasure crossingMass.toMeasure)

theorem crossingLaw_weights (b : Bool) :
    crossingLaw.real {b}=(bitGap b).height/(1+maxHeight) := by
  rw [crossingLaw,measureReal_def,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    crossingMass,PMF.bernoulli_apply]
  cases b
  · simp only [Bool.cond_false]
    change ((1-crossingProbability : ℝ≥0):ℝ)=_
    rw [NNReal.coe_sub crossingProbability_le_one]
    change 1-maxHeight/(1+maxHeight)=1/(1+maxHeight)
    have hd : (1+maxHeight) ≠ 0 := by linarith only [maxHeight_pos]
    field_simp [hd]
    <;> ring
  · simp only [Bool.cond_true,ENNReal.coe_toReal]
    rfl

def phaseLaw : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

instance : IsProbabilityMeasure phaseLaw where
  measure_univ := by rw [phaseLaw,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero,ENNReal.ofReal_one]

abbrev CrossingEnvironment := (Bool × (ℕ→Bool)) × ℝ

def crossingEnvironmentLaw : Measure CrossingEnvironment :=
  (crossingLaw.prod (fairLaw ℕ)).prod phaseLaw

instance : IsProbabilityMeasure crossingEnvironmentLaw :=
  inferInstanceAs (IsProbabilityMeasure ((crossingLaw.prod (fairLaw ℕ)).prod phaseLaw))

def phaseClamp (u : ℝ) := max 0 (min 1 u)

theorem phaseClamp_mem (u : ℝ) : 0 ≤ phaseClamp u ∧ phaseClamp u ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem phaseClamp_ae : ∀ᵐ u ∂phaseLaw, phaseClamp u=u := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico (0:ℝ) 1) measurableSet_Ico] with u h
  unfold phaseClamp
  rw [min_eq_right h.2.le,max_eq_right h.1]

/-- Recenter the indexing at the first nonnegative layer. At index -1
the length-biased gap straddles the origin; strictly earlier gaps use
the independent ordinary past. Nonnegative marks are overwritten by
the separately sampled ordinary future. -/
def crossingStack (e : CrossingEnvironment) : Stacking where
  mark := fun i => match i with
    | .ofNat _ => Gap.ortho
    | .negSucc 0 => bitGap e.1.1
    | .negSucc (n+1) => bitGap (e.1.2 n)
  horizontalOrigin := 0
  verticalOrigin := phaseClamp e.2 * (bitGap e.1.1).height

theorem crossingStack_origin_bounds (e : CrossingEnvironment) :
    0 ≤ (crossingStack e).verticalOrigin ∧ (crossingStack e).verticalOrigin ≤ maxHeight := by
  have h := (bitGap_height_bounds e.1.1)
  have h0 : 0 ≤ (bitGap e.1.1).height := zero_le_one.trans h.1
  exact ⟨mul_nonneg (phaseClamp_mem _).1 h0,
    (mul_le_of_le_one_left h0 (phaseClamp_mem _).2).trans h.2⟩

theorem crossingStack_mark_observable {E : Type*} [MeasurableSpace E] (f : Gap→E) (i : ℤ) :
    Measurable (fun e => f ((crossingStack e).mark i)) := by
  cases i with
  | ofNat n =>
    change Measurable (fun _ : CrossingEnvironment => f Gap.ortho)
    exact measurable_const
  | negSucc n =>
    cases n with
    | zero =>
      exact (Measurable.of_discrete : Measurable (fun b => f (bitGap b))).comp
        (measurable_fst.comp measurable_fst)
    | succ n =>
      exact (Measurable.of_discrete : Measurable (fun b => f (bitGap b))).comp
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst))

theorem crossingStack_origin_measurable :
    Measurable (fun e => (crossingStack e).verticalOrigin) := by
  have hC : Measurable phaseClamp := by unfold phaseClamp; fun_prop
  exact (hC.comp measurable_snd).mul
    ((Measurable.of_discrete : Measurable (fun b => (bitGap b).height)).comp
      (measurable_fst.comp measurable_fst))

abbrev CountEnvironment := CrossingEnvironment × ((ℕ→Bool) × R3)

def equilibriumCountLaw : Measure CountEnvironment :=
  crossingEnvironmentLaw.prod ((fairLaw ℕ).prod horizontalLaw)

def equilibriumBallCount (R : ℝ) (z : CountEnvironment) : ℝ :=
  (crossingStack z.1).forwardBallCount R z.2

theorem crossingForward_mark_observable {E : Type*} [MeasurableSpace E] (f : Gap→E) (i : ℤ) :
    Measurable (fun z : CrossingEnvironment × (ℕ→Bool) =>
      f (((crossingStack z.1).forwardStack z.2).mark i)) := by
  unfold Stacking.forwardStack
  simp only
  by_cases hi : 0 ≤ i
  · simp only [if_pos hi]
    exact (Measurable.of_discrete : Measurable (fun b => f (bitGap b))).comp
      ((measurable_pi_apply i.toNat).comp measurable_snd)
  · simp only [if_neg hi]
    exact (crossingStack_mark_observable f i).comp measurable_fst

set_option maxHeartbeats 2500000 in
theorem equilibriumBallCount_measurable {R : ℝ} (hR : 0≤R) : Measurable (equilibriumBallCount R) := by
  let P := CrossingEnvironment × (ℕ→Bool)
  let F (z : P) : Stacking := (crossingStack z.1).forwardStack z.2
  have hH : Measurable (fun z : P => (F z).horizontalOrigin) := by
    change Measurable (fun _ : P => (0:R3))
    exact measurable_const
  have hV : Measurable (fun z : P => (F z).verticalOrigin) := by
    change Measurable (fun z : P => (crossingStack z.1).verticalOrigin)
    exact crossingStack_origin_measurable.comp measurable_fst
  have hHS (i : ℤ) : Measurable (fun z : P => ((F z).mark i).shift) :=
    crossingForward_mark_observable Gap.shift i
  have hVS (i : ℤ) : Measurable (fun z : P => ((F z).mark i).height) :=
    crossingForward_mark_observable Gap.height i
  have hh (i : ℤ) : Measurable (fun z : P => (F z).horizontal i) :=
    Stacking.measurable_horizontal_family (F := F) hH hHS i
  have hv (i : ℤ) : Measurable (fun z : P => (F z).vertical i) :=
    Stacking.measurable_vertical_family (F := F) hV hVS i
  let G (z : P×R3) : ℝ := (F z.1).ballCount R z.2
  have hB : Measurable G := Stacking.ballCount_measurable_family F hh hv hR
  let rearrange (z : CountEnvironment) : P × R3 := ((z.1,z.2.1),z.2.2)
  have he : Measurable rearrange := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    |>.prodMk (measurable_snd.comp measurable_snd)
  change Measurable (G ∘ rearrange)
  exact hB.comp he

/-- For the explicit length-biased renewal sampling law and independent
horizontal FCC-cell translation, the actual number of four-ball
centers has variance at least a positive constant times R⁷. -/
theorem equilibrium_ball_count_variance {R : ℝ} (hR : 16*maxHeight ≤ R) :
    Stacking.ballVarianceCoeff*R^7 ≤ Var[equilibriumBallCount R;equilibriumCountLaw] := by
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) maxHeight_pos.le).trans hR
  obtain ⟨M,hM,hBound⟩ := Stacking.ballCount_uniform_real R
  exact product_variance_ge_uniform_section (μ := crossingEnvironmentLaw)
    (ν := (fairLaw ℕ).prod horizontalLaw) (equilibriumBallCount R)
    (equilibriumBallCount_measurable hR₀) hM
    (fun z => hBound ((crossingStack z.1).forwardStack z.2.1) z.2.2)
    (fun e => (crossingStack e).forward_ballCount_variance
      (crossingStack_origin_bounds e).1 (crossingStack_origin_bounds e).2 hR)

#print axioms crossingLaw_weights
#print axioms equilibrium_ball_count_variance

end
end TSStack
