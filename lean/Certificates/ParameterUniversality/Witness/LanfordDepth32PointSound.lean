import Witness.LanfordDeepPrefix
import Witness.LanfordForwardTubeReplay

namespace FeigenbaumTangency
open Function Set
noncomputable section
namespace LanfordGrid.Point

/-- Closed tests for a point evaluation. The output row is its actual
rounded representative, rather than a second assumed approximation. -/
structure StepCheck (truncation : ℕ) (a b : Row) : Prop where
  scale_pos : 0 < scaleNum a
  arg₁ : (arg truncation (first truncation a)).size ≤ unit
  arg₂ : (arg truncation (second truncation a)).size ≤ unit
  output : (value truncation a).center=b

/-- For a step still in the repaired coefficient ball, check the point
calculation, weighted containment of the input ball, and the radius budget. -/
structure CheckedStep (truncation : ℕ) (a b : Row) (r r' : ℤ) : Prop where
  point : StepCheck truncation a b
  inside : 5000*((Ball.exact (subRaw a oldRow)).weightedSize+r)≤3*unit
  budget : 6*r+10*(value truncation a).radius≤r'

def weightedRow (a : Row) : WienerCoeffs := lanfordWeight (coeffs a unit)

theorem StepCheck.residual_to (n : ℕ) {a b : Row} (h : StepCheck n a b) :
    ‖lanfordWeightedReturn (weightedRow a)-weightedRow b‖≤
      10*((value n a).radius:ℝ)/(unit:ℝ) := by
  have he := value_sound n a h.scale_pos h.arg₁ h.arg₂
  change ‖lanfordWienerReturn (coeffs a unit)-coeffs (value n a).center unit‖≤_ at he
  rw [h.output] at he
  unfold weightedRow lanfordWeightedReturn
  rw [lanford_unweight_weight,←lanfordWeight_sub_for_modulus]
  exact ((lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))).trans_eq (by ring)

theorem tube_inside_of_check {a : Row} {r : ℤ}
    (h : 5000*((Ball.exact (subRaw a oldRow)).weightedSize+r)≤3*unit) :
    Metric.closedBall (weightedRow a) ((r:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  intro z hz
  have hInt : 5000*(((Ball.exact (subRaw a oldRow)).weightedSize:ℝ)+(r:ℝ))≤3*(unit:ℝ) := by
    exact_mod_cast h
  have h₁ : ‖z-weightedRow a‖≤(r:ℝ)/(unit:ℝ) := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have h₂ := Ball.weightedSize_sound (Ball.exact_sound (subRaw a oldRow))
  rw [coeffs_subRaw,lanfordWeight_sub_for_modulus,oldRow_rep,lanfordWeight_unweight] at h₂
  change ‖weightedRow a-lanfordWeightedCenter‖≤_ at h₂
  have ht := dist_triangle z (weightedRow a) lanfordWeightedCenter
  simp only [dist_eq_norm] at ht
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  have hh : (((Ball.exact (subRaw a oldRow)).weightedSize:ℝ)+(r:ℝ))/(unit:ℝ)≤
      (6:ℝ)/10000 := by
    apply (div_le_iff₀ unitR_pos).2
    linarith only [hInt]
  rw [add_div] at hh
  linarith only [ht,h₁,h₂,hh]

theorem CheckedStep.sound {n : ℕ} {a b : Row} {r r' : ℤ} (h : CheckedStep n a b r r') :
    LanfordForwardStep (weightedRow a) (weightedRow b) ((r:ℝ)/(unit:ℝ)) ((r':ℝ)/(unit:ℝ))
      6 (10*((value n a).radius:ℝ)/(unit:ℝ)) := by
  have hB := tube_inside_of_check h.inside
  refine ⟨fun q hq => (lanfordUnweight_domain_of_weighted_dist (hB hq)).forwardDomain,
    ?_,h.point.residual_to n,?_,by norm_num⟩
  · intro p hp
    have hD := lanfordUnweight_domain_of_weighted_dist (hB hp)
    rw [(lanfordWeightedReturn_hasFDerivAt hD).fderiv]
    exact lanfordReturn_derivative_norm_le_six (hB hp)
  · rw [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ unitR_pos.le
    exact_mod_cast h.budget

theorem endpoint_negative_of_inside {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    lanfordRealCoeffMap p 1≤ -(399:ℝ)/1000 := by
  rw [lanfordRealCoeffMap_endpoint]
  have hh := (lanfordUnweight_domain_of_weighted_dist hp).scale_interval.1
  change (399:ℝ)/1000 ≤ lanfordUnweight p 0-1 at hh
  rw [lanfordUnweight_zero] at hh
  linarith only [hh]

#print axioms StepCheck.residual_to
#print axioms tube_inside_of_check
#print axioms CheckedStep.sound

end LanfordGrid.Point

namespace LanfordGrid.Depth32

inductive Path where
  | left | middle | right
  deriving DecidableEq

def Path.amplitude : Path→ℝ
  | .left => lanfordDepth32Low
  | .middle => lanfordDepth32Mid
  | .right => lanfordDepth32High

def Path.amplitudeRat : Path→ℚ
  | .left => (4140379841:ℚ)/10^10
  | .middle => (4140379991:ℚ)/10^10
  | .right => (4140380141:ℚ)/10^10

theorem Path.amplitudeRat_cast (p : Path) : (p.amplitudeRat:ℝ)=p.amplitude := by
  cases p <;> simp only [Path.amplitudeRat,Path.amplitude,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    lanfordDepth32Low,lanfordDepth32Mid,lanfordDepth32High]

def Path.paramRat (p : Path) : ℚ := -(10*p.amplitudeRat/(((eigenScale:ℚ)/(unit:ℚ))^24))

theorem Path.paramRat_cast (p : Path) :
    (p.paramRat:ℝ)=trialLambda^8*lanfordDepth32Input p.amplitude := by
  have hμ : 0<trialLambda := by linarith only [trialLambda_bounds.1]
  unfold Path.paramRat lanfordDepth32Input
  push_cast
  rw [Path.amplitudeRat_cast]
  change -(10*p.amplitude/trialLambda^24)=_
  rw [show trialLambda^32=trialLambda^8*trialLambda^24 by rw [←pow_add]]
  field_simp [hμ.ne']

def Path.seedBall (p : Path) : Ball :=
  (Ball.exact deepRow).add ((Ball.exact eigenRow).scale 60 p.paramRat.num p.paramRat.den)

theorem Path.seedBall_sound (p : Path) :
    p.seedBall.Encloses (coeffs deepRow unit+(p.paramRat:ℝ) • coeffs eigenRow unit) := by
  have hd : (0:ℤ)<(p.paramRat.den:ℤ) := by exact_mod_cast p.paramRat.den_pos
  have h := Ball.scale_sound 60 p.paramRat.num hd (Ball.exact_sound eigenRow)
  have hr : (p.paramRat.num:ℝ)/(p.paramRat.den:ℤ)=(p.paramRat:ℝ) := by
    have he := congrArg (Rat.cast : ℚ→ℝ) (Rat.num_div_den p.paramRat)
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_natCast] using he
  rw [hr] at h
  exact Ball.add_sound (Ball.exact_sound deepRow) h

theorem Path.seed_round_error (p : Path) :
    ‖lanfordDeepLine (trialLambda^8*lanfordDepth32Input p.amplitude)-Point.weightedRow p.seedBall.center‖≤
      10*(p.seedBall.radius:ℝ)/(unit:ℝ) := by
  have h := (lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left (Path.seedBall_sound p) (by norm_num : (0:ℝ)≤10))
  rw [lanfordWeight_sub_for_modulus] at h
  change ‖lanfordWeight (coeffs deepRow unit+(p.paramRat:ℝ) • coeffs eigenRow unit)-
      Point.weightedRow p.seedBall.center‖≤(10:ℝ)*((p.seedBall.radius:ℝ)/(unit:ℝ)) at h
  have hAdd (u v : WienerCoeffs) : lanfordWeight (u+v)=lanfordWeight u+lanfordWeight v := by
    have h0 := lanfordWeight_sub_for_modulus (u+v) v
    rw [add_sub_cancel_right] at h0
    exact eq_add_of_sub_eq h0.symm
  rw [hAdd,lanfordWeight_smul,Path.paramRat_cast] at h
  exact h.trans_eq (by ring)

end LanfordGrid.Depth32
end
end FeigenbaumTangency
