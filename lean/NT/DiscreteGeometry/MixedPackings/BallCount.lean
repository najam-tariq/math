import NT.DiscreteGeometry.MixedPackings.HorizontalCount
import NT.DiscreteGeometry.MixedPackings.ForwardSliceVariance

open Set Finset Real MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace TSStack
noncomputable section

namespace Stacking

def translated (S : Stacking) (u : R3) : Stacking :=
  { S with horizontalOrigin := S.horizontalOrigin+u }

theorem translated_horizontal (S : Stacking) (u : R3) (i : ℤ) :
    (S.translated u).horizontal i = S.horizontal i+u := by
  change (S.horizontalOrigin+u)+twoSidedSum (fun j => (S.mark j).shift) i =
    (S.horizontalOrigin+twoSidedSum (fun j => (S.mark j).shift) i)+u
  abel

theorem translated_vertical (S : Stacking) (u : R3) (i : ℤ) :
    (S.translated u).vertical i = S.vertical i := rfl

def ballSites (S : Stacking) (R : ℝ) (u : R3) : Set Index :=
  {p | toEuclidean ((S.translated u).center p) ∈ Metric.ball 0 R}

/-- Count the actual centers in the open Euclidean four-ball. The set
uses the injective indexing of the packing, so there are no duplicates. -/
def ballCountRaw (S : Stacking) (R : ℝ) (u : R3) : ℝ≥0∞ :=
  ∑' p : Index, (S.ballSites R u).indicator (fun _ => 1) p

def ballCount (S : Stacking) (R : ℝ) (u : R3) : ℝ :=
  (S.ballCountRaw R u).toReal

theorem ballCountRaw_eq_encard (S : Stacking) (R : ℝ) (u : R3) :
    S.ballCountRaw R u = (S.ballSites R u).encard := by
  rw [ballCountRaw,← _root_.tsum_subtype (S.ballSites R u) (fun _ => (1:ℝ≥0∞)),
    ENNReal.tsum_set_one]

/-- Uniform boundedness on bounded windows follows just from the
packing separation. The bound does not depend on the particular word,
the phase, or the horizontal origin. -/
theorem uniform_ball_count (R : ℝ) :
    ∃ M : ℕ, ∀ (S : Stacking) (u : R3), S.ballCountRaw R u ≤ M := by
  classical
  let δ := sqrt 2/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let E := EuclideanSpace ℝ (Fin 4)
  obtain ⟨Q,hQ⟩ := (isCompact_closedBall (0:E) R).elim_finite_subcover
    (fun c : E => Metric.ball c δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hδ⟩)
  refine ⟨Q.card,fun S u => ?_⟩
  let A := S.ballSites R u
  let P := toEuclidean ∘ (S.translated u).center
  have hx (p : ↥A) : ∃ q∈Q, P p.1 ∈ Metric.ball q δ := by
    have hp : P p.1∈Metric.ball 0 R := p.2
    obtain ⟨c,hc,hp⟩ := Set.mem_iUnion₂.mp (hQ (Metric.ball_subset_closedBall hp))
    exact ⟨c,hc,hp⟩
  choose c hc hdist using hx
  let e (p : ↥A) : ↥Q := ⟨c p,hc p⟩
  have he : Function.Injective e := by
    intro p q h
    have hh : c p=c q := congrArg Subtype.val h
    by_contra hne
    have hidx : p.1 ≠ q.1 := fun he => hne (Subtype.ext he)
    have hl := (S.translated u).packing_lower p.1 q.1 hidx
    rw [distSq_eq_euclidean] at hl
    have hL : sqrt 2 ≤ dist (P p.1) (P q.1) := (sqrt_le_iff).2 ⟨dist_nonneg,hl⟩
    have hp : dist (P p.1) (c q) < δ := hh ▸ hdist p
    have hq : dist (P q.1) (c q) < δ := hdist q
    have htri := dist_triangle_right (P p.1) (P q.1) (c q)
    have hsmall : 2*δ < sqrt 2 := by dsimp [δ]; linarith only [sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
    linarith only [hp,hq,htri,hL,hsmall]
  letI : Finite (↥A) := Finite.of_injective e he
  letI : Fintype (↥A) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe] at hcard
  rw [ballCountRaw_eq_encard]
  change (A.encard:ℝ≥0∞) ≤ _
  rw [← ENNReal.tsum_set_one,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast hcard

theorem ballCountRaw_ne_top (S : Stacking) (R : ℝ) (u : R3) :
    S.ballCountRaw R u ≠ ∞ := by
  obtain ⟨M,hM⟩ := uniform_ball_count R
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hM S u)

theorem ballCountRaw_eq_slices (S : Stacking) {R : ℝ} (hR : 0 ≤ R) (u : R3) :
    S.ballCountRaw R u = ∑' j : ℤ, horizontalCount (sliceSet R (S.vertical j)) (S.horizontal j) u := by
  rw [ballCountRaw,ENNReal.tsum_prod']
  apply tsum_congr
  intro j
  apply tsum_congr
  intro z
  have he : (S.translated u).center (j,z) = (asReal z.1+u+S.horizontal j,S.vertical j) := by
    change ((S.translated u).horizontal j+asReal z.1,(S.translated u).vertical j)=_
    rw [S.translated_horizontal,S.translated_vertical]
    congr 1
    abel
  have hp : toEuclidean (asReal z.1+u+S.horizontal j,S.vertical j)∈Metric.ball 0 R ↔
      asReal z.1+u+S.horizontal j∈sliceSet R (S.vertical j) := by
    rw [Metric.mem_ball,← pow_lt_pow_iff_left₀ dist_nonneg hR (by decide : 2 ≠ 0)]
    have hd := distSq_eq_euclidean (0:Point) (asReal z.1+u+S.horizontal j,S.vertical j)
    have h0 : toEuclidean (0:Point)=0 := by
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i <;> rfl
    rw [h0,dist_comm] at hd
    rw [← hd]
    simp [distSq,sliceSet]
  have hP : (j,z) ∈ S.ballSites R u ↔
      asReal z.1+u+S.horizontal j∈sliceSet R (S.vertical j) := by
    change toEuclidean ((S.translated u).center (j,z))∈Metric.ball 0 R ↔ _
    rw [he]
    exact hp
  by_cases h : (j,z) ∈ S.ballSites R u
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hP.mp h)]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hh => h (hP.mpr hh))]


theorem ballCountRaw_average (S : Stacking) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ u, S.ballCountRaw R u ∂horizontalLaw) =
      ∑' j : ℤ, ENNReal.ofReal ((unitBallVolume3/2)*slice R (S.vertical j)) := by
  simp_rw [S.ballCountRaw_eq_slices hR]
  rw [lintegral_tsum (fun j =>
    (horizontalCount_measurable _ (sliceSet_measurable R (S.vertical j)) _).aemeasurable)]
  apply tsum_congr
  intro j
  exact horizontal_slice_count_average _ _ _

theorem ballCount_average_of_origin (S : Stacking) {R : ℝ} (hR : 0 ≤ R)
    (h₀ : 0 ≤ S.verticalOrigin) (h₁ : S.verticalOrigin ≤ maxHeight) :
    (∫ u, S.ballCount R u ∂horizontalLaw) =
      (unitBallVolume3/2)*(∑ j ∈ sliceWindow R, slice R (S.vertical j)) := by
  have hm : Measurable (S.ballCountRaw R) := by
    have he : S.ballCountRaw R = fun u =>
        ∑' j : ℤ, horizontalCount (sliceSet R (S.vertical j)) (S.horizontal j) u :=
      funext (S.ballCountRaw_eq_slices hR)
    rw [he]
    exact Measurable.ennreal_tsum (fun j => horizontalCount_measurable _ (sliceSet_measurable R (S.vertical j)) _)
  have h0 : 0 ≤ S.vertical 0 := by simpa [vertical,twoSidedSum_zero] using h₀
  have h1 : S.vertical 0 ≤ maxHeight := by simpa [vertical,twoSidedSum_zero] using h₁
  change (∫ u,(S.ballCountRaw R u).toReal ∂horizontalLaw) = _
  rw [integral_toReal hm.aemeasurable (Filter.Eventually.of_forall (fun u => (S.ballCountRaw_ne_top R u).lt_top)),
    S.ballCountRaw_average hR,
    tsum_eq_sum (s := sliceWindow R) (fun j hj => by rw [slice_zero_outside_window hR h0 h1 hj,
      mul_zero,ENNReal.ofReal_zero]),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  have he (j : ℤ) : (ENNReal.ofReal ((unitBallVolume3/2)*slice R (S.vertical j))).toReal =
      (unitBallVolume3/2)*slice R (S.vertical j) :=
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg unitBallVolume3_pos.le (by norm_num))
      (by unfold slice; positivity))
  simp_rw [he]
  rw [Finset.mul_sum]

end Stacking

#print axioms Stacking.ballCountRaw_eq_encard
#print axioms Stacking.uniform_ball_count
#print axioms Stacking.ballCount_average_of_origin

end
end TSStack
