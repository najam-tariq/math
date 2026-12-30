import Witness.FlipChordSign
import Witness.MovingSpatialChords

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function LanfordGrid
open scoped Topology
noncomputable section

theorem direction_diff (Q : ℝ→WienerCoeffs) (s t : ℝ) {x : ℝ} (hx : |x|<1) :
    let v := slope Q s t
    let H := fun t => lanfordRealCoeffMap (Q t)
    let U := lanfordRealCoeffDirection v
    H t x-H s x=(t-s)*U x ∧ deriv (H t) x-deriv (H s) x=(t-s)*deriv U x := by
  intro v H U
  have hEq : (fun x => H t x-H s x) =ᶠ[𝓝 x] fun x => (t-s)*U x := by
    filter_upwards [continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx)] with y hy
    have h : |y|≤1 := le_of_lt hy
    unfold H U
    rw [lanfordRealCoeffMap_eq_affine _ h,lanfordRealCoeffMap_eq_affine _ h,
      ←lanfordRealCoeffDirectionCLM_apply v h,add_sub_add_left_eq_sub,←map_sub]
    have he : Q t-Q s=(t-s) • v := (sub_smul_slope Q s t).symm
    rw [he,map_smul,smul_eq_mul]
  refine ⟨hEq.eq_of_nhds,?_⟩
  have he := hEq.deriv_eq
  rw [deriv_fun_sub (lanfordRealCoeffMap_analyticAt _ hx.le).differentiableAt
    (lanfordRealCoeffMap_analyticAt _ hx.le).differentiableAt,deriv_const_mul_field] at he
  exact he

theorem direction_bounds (v : WienerCoeffs) {x : ℝ} (hx : |x|<1) :
    |lanfordRealCoeffDirection v x|≤2*‖v‖ ∧ |deriv (lanfordRealCoeffDirection v) x|≤2*‖v‖ := by
  have h0 : lanfordRealCoeffMap 0 =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx)] with y hy
    rw [lanfordRealCoeffMap_eq_affine 0 (le_of_lt hy),map_zero,add_zero]
  have h := lanford_coeff_value_slope_errors v 0 hx
  rw [sub_zero,h0.eq_of_nhds,h0.deriv_eq,deriv_const,sub_zero] at h
  have h2 : x^2≤1 := by simpa using pow_le_one₀ (n:=2) (abs_nonneg x) hx.le
  have h3 : |x|^3≤1 := pow_le_one₀ (abs_nonneg x) hx.le
  unfold lanfordRealCoeffDirection
  rw [deriv_sub_const]
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith only [h2]) (norm_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hx,h3]) (norm_nonneg _))⟩

theorem reference_chords_bounded {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p) (s : ℝ) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[Icc (14/100:ℝ) (16/100)] s, t≠s → ‖slope (g.orbit 32) s t‖≤M := by
  let r := fun i : Fin 9 =>
    ‖Point.weightedRow ((cell i).v 16)‖+((cell i).chordError 16:ℝ)
  obtain ⟨M,hM⟩ := (finite_range r).bddAbove
  refine ⟨M,?_⟩
  filter_upwards [common_chord_cell g hp hn s] with t ht hne
  obtain ⟨i,hS,hT,_⟩ := ht
  have hdir := coefficient_slope_of_chords (flip_cell_chords i) g hp hn hS hT hne
  refine le_trans ?_ (hM (mem_range_self i))
  unfold r
  exact (norm_le_norm_sub_add _ _).trans (by linarith only [hdir])

#print axioms direction_diff
#print axioms reference_chords_bounded
end
end FeigenbaumTangency.LanfordFlipBox
