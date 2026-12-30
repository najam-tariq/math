import NT.DiscreteGeometry.MixedPackings.BallCount
import NT.DiscreteGeometry.MixedPackings.ProductVariance

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

namespace Stacking

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the actual count in any measurable family of
stacks, with horizontal translation sampled as a second coordinate. -/
theorem ballCountRaw_measurable_family (F : Ω→Stacking)
    (hh : ∀ j, Measurable (fun x => (F x).horizontal j))
    (hv : ∀ j, Measurable (fun x => (F x).vertical j)) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun z : Ω×R3 => (F z.1).ballCountRaw R z.2) := by
  simp_rw [ballCountRaw_eq_slices _ hR]
  apply Measurable.ennreal_tsum
  intro j
  unfold horizontalCount
  apply Measurable.ennreal_tsum
  intro k
  have hx : Measurable (fun z : Ω×R3 => asReal k.1+z.2+(F z.1).horizontal j) :=
    (measurable_const.add measurable_snd).add ((hh j).comp measurable_fst)
  have hs : Measurable (fun u : R3 => sqr u) := by unfold sqr; fun_prop
  let E := {z : Ω×R3 | sqr (asReal k.1+z.2+(F z.1).horizontal j)+((F z.1).vertical j)^2 < R^2}
  have he : MeasurableSet E := measurableSet_lt ((hs.comp hx).add
    (((hv j).comp measurable_fst).pow_const 2)) measurable_const
  exact measurable_const.indicator he

theorem ballCount_measurable_family (F : Ω→Stacking)
    (hh : ∀ j, Measurable (fun x => (F x).horizontal j))
    (hv : ∀ j, Measurable (fun x => (F x).vertical j)) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun z : Ω×R3 => (F z.1).ballCount R z.2) :=
  (ballCountRaw_measurable_family F hh hv hR).ennreal_toReal

theorem ballCount_uniform_real (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (S : Stacking) (u : R3), |S.ballCount R u| ≤ M := by
  obtain ⟨M,hM⟩ := uniform_ball_count R
  refine ⟨M,Nat.cast_nonneg _,fun S u => ?_⟩
  rw [ballCount,abs_of_nonneg ENNReal.toReal_nonneg]
  have hh := (ENNReal.toReal_le_toReal (S.ballCountRaw_ne_top R u)
    (ENNReal.natCast_ne_top M)).mpr (hM S u)
  simpa only [ENNReal.toReal_natCast] using hh

theorem measurable_twoSidedSum {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableNeg G] [MeasurableAdd₂ G] (f : ℤ→Ω→G)
    (hf : ∀ i, Measurable (f i)) (i : ℤ) :
    Measurable (fun x => twoSidedSum (fun j => f j x) i) := by
  cases i with
  | ofNat n => exact Finset.measurable_sum _ (fun j _ => hf (.ofNat j))
  | negSucc n => exact (Finset.measurable_sum _ (fun j _ => hf (.negSucc j))).neg

theorem measurable_horizontal_family {F : Ω→Stacking}
    (hOrigin : Measurable (fun x => (F x).horizontalOrigin))
    (hMark : ∀ i, Measurable (fun x => ((F x).mark i).shift)) :
    ∀ j, Measurable (fun x => (F x).horizontal j) :=
  fun j => hOrigin.add (measurable_twoSidedSum _ hMark j)

theorem measurable_vertical_family {F : Ω→Stacking}
    (hOrigin : Measurable (fun x => (F x).verticalOrigin))
    (hMark : ∀ i, Measurable (fun x => ((F x).mark i).height)) :
    ∀ j, Measurable (fun x => (F x).vertical j) :=
  fun j => hOrigin.add (measurable_twoSidedSum _ hMark j)

theorem forwardHorizontal_measurable (S : Stacking) (j : ℤ) :
    Measurable (fun x : ℕ→Bool => (S.forwardStack x).horizontal j) := by
  apply measurable_horizontal_family (F := S.forwardStack) measurable_const _ j
  intro i
  unfold forwardStack
  simp only
  by_cases h : 0 ≤ i
  · simp only [if_pos h]
    exact (Measurable.of_discrete : Measurable
      (fun b : Bool => (cond b Gap.tetra Gap.ortho).shift)).comp (measurable_pi_apply _)
  · simp only [if_neg h]
    exact measurable_const

def ballVarianceCoeff : ℝ := (unitBallVolume3/2)^2 * varianceCoeff

theorem ballVarianceCoeff_pos : 0 < ballVarianceCoeff := by
  unfold ballVarianceCoeff
  have h := unitBallVolume3_pos
  have h' := varianceCoeff_pos
  positivity

def forwardBallCount (S : Stacking) (R : ℝ) (z : (ℕ→Bool)×R3) : ℝ :=
  (S.forwardStack z.1).ballCount R z.2

theorem forwardBallCount_measurable (S : Stacking) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (S.forwardBallCount R) :=
  ballCount_measurable_family _ S.forwardHorizontal_measurable S.forwardHeight_measurable hR

/-- The R⁷ lower bound for actual four-ball counts, with independently
uniform horizontal translation and fair future gaps, conditional on any
fixed past and initial positive-layer height in the allowed interval. -/
theorem forward_ballCount_variance (S : Stacking) (h₀ : 0 ≤ S.verticalOrigin)
    (h₁ : S.verticalOrigin ≤ maxHeight) {R : ℝ} (hR : 16*maxHeight ≤ R) :
    ballVarianceCoeff*R^7 ≤ Var[S.forwardBallCount R;(fairLaw ℕ).prod horizontalLaw] := by
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) maxHeight_pos.le).trans hR
  obtain ⟨M,hM,hBound⟩ := ballCount_uniform_real R
  have hAvg := product_variance_ge_sectionMean (μ := fairLaw ℕ) (ν := horizontalLaw)
    (S.forwardBallCount R) (S.forwardBallCount_measurable hR₀) hM
    (fun z => hBound (S.forwardStack z.1) z.2)
  have he : sectionMean horizontalLaw (S.forwardBallCount R) =
      fun x => (unitBallVolume3/2)*S.forwardSlices R x := by
    funext x
    exact (S.forwardStack x).ballCount_average_of_origin hR₀ h₀ h₁
  rw [he,variance_const_mul] at hAvg
  apply le_trans _ hAvg
  rw [ballVarianceCoeff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.forward_slice_variance_explicit h₀ h₁ R hR) (sq_nonneg _)

end Stacking
end

#print axioms Stacking.forward_ballCount_variance

end TSStack
