import Witness.LanfordBulkFastReplay
import Witness.LanfordWorkingShellReplay

namespace FeigenbaumTangency.LanfordGrid
open Filter
noncomputable section

def bulkGrid : ℤ := 10^8

structure BulkCell where
  lo : ℤ
  hi : ℤ
  points : List Row
  directions : List Row
  radii : List ℤ
  errors : List ℤ

def BulkCell.left (B : BulkCell) : ℝ := (B.lo:ℝ)/(bulkGrid:ℝ)
def BulkCell.right (B : BulkCell) : ℝ := (B.hi:ℝ)/(bulkGrid:ℝ)
def BulkCell.mid (B : BulkCell) : ℝ := ((B.lo:ℝ)+(B.hi:ℝ))/(2*bulkGrid)
def BulkCell.width (B : BulkCell) : ℝ := ((B.hi-B.lo:ℤ):ℝ)/(2*bulkGrid)

def BulkCell.tube (B : BulkCell) (j : ℕ) : ForwardGridTube :=
  ⟨B.points.getD j [],B.radii.getD j 0⟩
def BulkCell.v (B : BulkCell) (j : ℕ) : Row := B.directions.getD j []
def BulkCell.e (B : BulkCell) (j : ℕ) : ℤ := B.errors.getD j 0
def BulkCell.realError (B : BulkCell) (j : ℕ) : ℝ := (B.e j:ℝ)/(unit:ℝ)

def bulkTrialScale : ℚ := -10/(((eigenScale:ℚ)/(unit:ℚ))^16)

def BulkCell.midRat (B : BulkCell) : ℚ := ((B.lo:ℚ)+(B.hi:ℚ))/(2*bulkGrid)

def bulkRoundedTrial (a : ℚ) : Ball := (Ball.exact eigenRow).scale 60 a.num a.den

def BulkCell.roundCenter (B : BulkCell) : Ball :=
  (Ball.exact deepRow).add (bulkRoundedTrial (bulkTrialScale*B.midRat))

def bulkRoundDirection : Ball := bulkRoundedTrial bulkTrialScale

theorem BulkCell.mid_sub_width (B : BulkCell) : B.mid-B.width=B.left := by
  unfold BulkCell.mid BulkCell.width BulkCell.left
  push_cast
  ring

theorem BulkCell.mid_add_width (B : BulkCell) : B.mid+B.width=B.right := by
  unfold BulkCell.mid BulkCell.width BulkCell.right
  push_cast
  ring

private theorem bulkRoundedTrial_sound (a : ℚ) :
    (bulkRoundedTrial a).Encloses ((a:ℝ) • coeffs eigenRow unit) := by
  have hd : (0:ℤ)<(a.den:ℤ) := by exact_mod_cast a.den_pos
  have h := Ball.scale_sound 60 a.num hd (Ball.exact_sound eigenRow)
  have he : (a.num:ℝ)/(a.den:ℤ)=(a:ℝ) := by
    have hh := congrArg (Rat.cast : ℚ→ℝ) (Rat.num_div_den a)
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_natCast] using hh
  rwa [he] at h

private theorem bulkTrialScale_cast : (bulkTrialScale:ℝ)= -(10:ℝ)/trialLambda^16 := by
  unfold bulkTrialScale trialLambda
  push_cast
  ring

private theorem bulk_center_error (B : BulkCell) (hC : B.roundCenter.center=(B.tube 0).coeff) :
    ‖lanfordDeepLine (-(10*B.mid/trialLambda^16))-Point.weightedRow (B.tube 0).coeff‖≤
      10*(B.roundCenter.radius:ℝ)/(unit:ℝ) := by
  have h := Ball.add_sound (Ball.exact_sound deepRow) (bulkRoundedTrial_sound (bulkTrialScale*B.midRat))
  change ‖coeffs deepRow unit+((bulkTrialScale*B.midRat:ℚ):ℝ) • coeffs eigenRow unit-
    coeffs B.roundCenter.center unit‖≤_ at h
  have hh := (lanfordWeight_norm_for_modulus _).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤10))
  rw [lanfordWeight_sub_for_modulus,hC] at hh
  have hAdd (u v : WienerCoeffs) : lanfordWeight (u+v)=lanfordWeight u+lanfordWeight v := by
    have hh := lanfordWeight_sub_for_modulus (u+v) v
    rw [add_sub_cancel_right] at hh
    exact eq_add_of_sub_eq hh.symm
  have hScale : ((bulkTrialScale*B.midRat:ℚ):ℝ)= -(10*B.mid/trialLambda^16) := by
    rw [Rat.cast_mul,bulkTrialScale_cast]
    unfold BulkCell.midRat BulkCell.mid
    push_cast
    ring
  rw [hAdd,lanfordWeight_smul,hScale] at hh
  exact hh.trans_eq (by unfold BulkCell.roundCenter; ring)

private theorem bulk_direction_error (B : BulkCell) (hV : bulkRoundDirection.center=B.v 0) :
    ‖(-(10:ℝ)/trialLambda^16) • trialVector-Point.weightedRow (B.v 0)‖≤
      10*(bulkRoundDirection.radius:ℝ)/(unit:ℝ) := by
  have h := bulkRoundedTrial_sound bulkTrialScale
  change ‖(bulkTrialScale:ℝ) • coeffs eigenRow unit-coeffs bulkRoundDirection.center unit‖≤_ at h
  have hh := (lanfordWeight_norm_for_modulus _).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤10))
  rw [lanfordWeight_sub_for_modulus,lanfordWeight_smul,bulkTrialScale_cast,hV] at hh
  exact hh.trans_eq (by unfold bulkRoundDirection; ring)

/-- All rounding conditions for the entry use the two rational
multiplications from the already checked analytic entry. -/
structure BulkEntryCheck (B : BulkCell) : Prop where
  positive : 0<B.lo
  high : B.right≤lanfordDepth32High
  ordered : B.lo≤B.hi
  center_row : B.roundCenter.center=(B.tube 0).coeff
  direction_row : bulkRoundDirection.center=B.v 0
  budget : (2*bulkGrid)*(11*10^55+10*B.roundCenter.radius)+
    (B.hi-B.lo)*10*bulkRoundDirection.radius≤(2*bulkGrid)*B.e 0

theorem BulkEntryCheck.low {B : BulkCell} (h : BulkEntryCheck B) : 0<B.mid-B.width := by
  rw [B.mid_sub_width]
  exact div_pos (by exact_mod_cast h.positive) (by norm_num [bulkGrid])

theorem BulkEntryCheck.entry {B : BulkCell} (h : BulkEntryCheck B) {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) (x : ℝ) (hx : |x|≤B.width) :
    ‖g.orbit 16 (B.mid+x)-((B.tube 0).center+x • Point.weightedRow (B.v 0))‖≤B.realError 0 := by
  have hC := bulk_center_error B h.center_row
  have hV := bulk_direction_error B h.direction_row
  have hh := g.affine_shell_seed16_of_rounding hp hN h.low.le (B.mid_add_width ▸ h.high)
    hC hV x hx
  refine hh.trans ?_
  have hB : (2*(bulkGrid:ℝ))*(11*10^55+10*(B.roundCenter.radius:ℝ))+
      ((B.hi:ℝ)-(B.lo:ℝ))*10*(bulkRoundDirection.radius:ℝ)≤
      (2*(bulkGrid:ℝ))*(B.e 0:ℝ) := by exact_mod_cast h.budget
  have hq : 0<(2:ℝ)*bulkGrid := by norm_num [bulkGrid]
  have hR := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hB hq.le) unitR_pos.le
  unfold BulkCell.width BulkCell.realError
  push_cast
  convert hR using 1 <;> field_simp [hq.ne',unitR_pos.ne'] <;> norm_num [bulkGrid,unit] <;> ring

theorem BulkCell.terminal_size_of_grid (B : BulkCell) (hO : B.lo≤B.hi)
    (h : (B.hi-B.lo)*(Ball.exact (B.v 16)).weightedSize+(2*bulkGrid)*B.e 16 ≤
      (2*bulkGrid)*(B.tube 16).error) :
    B.width*‖Point.weightedRow (B.v 16)‖+B.realError 16≤((B.tube 16).error:ℝ)/(unit:ℝ) := by
  have hv := Ball.weightedSize_sound (Ball.exact_sound (B.v 16))
  change ‖Point.weightedRow (B.v 16)‖≤_ at hv
  have hN : 0≤B.width := div_nonneg (by exact_mod_cast sub_nonneg.mpr hO) (by norm_num [bulkGrid])
  refine (add_le_add (mul_le_mul_of_nonneg_left hv hN) le_rfl).trans ?_
  have hB : ((B.hi:ℝ)-(B.lo:ℝ))*((Ball.exact (B.v 16)).weightedSize:ℝ)+
      (2*(bulkGrid:ℝ))*(B.e 16:ℝ)≤(2*(bulkGrid:ℝ))*((B.tube 16).error:ℝ) := by exact_mod_cast h
  have hq : 0<(2:ℝ)*bulkGrid := by norm_num [bulkGrid]
  have hR := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hB hq.le) unitR_pos.le
  unfold BulkCell.width BulkCell.realError
  push_cast
  convert hR using 1 <;> field_simp [hq.ne',unitR_pos.ne',(by norm_num [bulkGrid] : (bulkGrid:ℝ)≠0)] <;> ring

theorem BulkCell.checked_replay (B : BulkCell) {k : ℕ}
    (hE : BulkEntryCheck B)
    (hSteps : ∀ j<16, ∃ L ε η,
      LanfordAffineStep (B.tube j).center (Point.weightedRow (B.v j)) (B.tube (j+1)).center
        (Point.weightedRow (B.v (j+1))) B.width (((B.tube j).error:ℝ)/(unit:ℝ))
        (B.realError j) (B.realError (j+1)) L ε η)
    (hGuards : ∀ j<16, (B.tube j).WideGuards k)
    (hUpper : ∀ j<16, 10*(B.tube j).a+(B.tube j).error≤5*unit)
    (hLast : (B.hi-B.lo)*(Ball.exact (B.v 16)).weightedSize+(2*bulkGrid)*B.e 16 ≤
      (2*bulkGrid)*(B.tube 16).error)
    (hSign : (B.tube 16).RawFourNegative) :
    WorkingShellReplay B.mid B.width B.tube B.v B.realError k :=
  ⟨hE.low,B.mid_add_width ▸ hE.high,hE.entry,hSteps,hGuards,hUpper,
    B.terminal_size_of_grid hE.ordered hLast,hSign⟩

#print axioms BulkEntryCheck.entry
#print axioms BulkCell.checked_replay

end
end FeigenbaumTangency.LanfordGrid
