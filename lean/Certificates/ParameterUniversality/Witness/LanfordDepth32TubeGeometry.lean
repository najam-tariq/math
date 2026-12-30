import Witness.LanfordDepth32OrbitData
import Witness.LanfordSharedForwardTube

namespace FeigenbaumTangency
open Set
noncomputable section
namespace LanfordGrid.Depth32

def Path.rows : Path→List Row
  | .left => Left.centers
  | .middle => Middle.centers
  | .right => Right.centers

def Path.errors : Path→List ℤ
  | .left => Left.radii
  | .middle => Middle.radii
  | .right => Right.radii

def Path.row (p : Path) (n : ℕ) : Row := p.rows.getD n []

def Path.radius (p : Path) (n : ℕ) : ℤ := p.errors.getD n 0

def Path.center (p : Path) (n : ℕ) : WienerCoeffs := Point.weightedRow (p.row n)

/-- At all stored times the two smaller endpoint balls lie inside
the common midpoint ball. These are finite geometric checks only. -/
theorem Path.shared_ball (p : Path) (n : ℕ) (hn : n≤24) :
    (Ball.exact (subRaw (p.row n) (Path.middle.row n))).weightedSize+p.radius n≤
      Path.middle.radius n := by
  cases p <;> interval_cases n <;> decide +kernel

theorem Path.subset_midpoint (p : Path) (n : ℕ) (hn : n≤24) :
    Metric.closedBall (p.center n) ((p.radius n:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall (Path.middle.center n) ((Path.middle.radius n:ℝ)/(unit:ℝ)) :=
  Point.tube_subset_of_check (p.shared_ball n hn)

theorem Path.center_endpoint (p : Path) (n : ℕ) :
    lanfordRealCoeffMap (p.center n) 1=1-(((p.row n).getD 0 0:ℤ):ℝ)/(unit:ℝ) := by
  rw [lanfordRealCoeffMap_endpoint,Path.center,Point.weightedRow,lanfordWeight_zero,coeffs_apply]
  ring

private theorem earlier_head_arithmetic (n : ℕ) (hn : n < 24) :
    131*unit≤100*(Path.middle.row n).getD 0 0-10*Path.middle.radius n := by
  interval_cases n <;> decide +kernel

/-- Every stored midpoint ball before depth 32 guarantees a negative
real endpoint, independently of the orbit enclosure proof. -/
theorem midpoint_earlier_endpoint {n : ℕ} (hn : n < 24) {p : WienerCoeffs}
    (hp : ‖p-Path.middle.center n‖≤((Path.middle.radius n:ℝ)/(unit:ℝ))) :
    lanfordRealCoeffMap p 1≤ -(31:ℝ)/100 := by
  have hInt : 131*(unit:ℝ)≤100*(((Path.middle.row n).getD 0 0:ℤ):ℝ)-10*(Path.middle.radius n:ℝ) := by
    exact_mod_cast earlier_head_arithmetic n hn
  have hNear := (abs_le.mp (lanford_forward_endpoint_error hp)).2
  rw [Path.center_endpoint] at hNear
  have hCenter : (((Path.middle.row n).getD 0 0:ℤ):ℝ)/(unit:ℝ)-
      ((Path.middle.radius n:ℝ)/(unit:ℝ))/10 ≥ (131:ℝ)/100 := by
    rw [div_div,show (unit:ℝ)*10=10*(unit:ℝ) by ring,←div_div,←sub_div]
    apply (le_div_iff₀ unitR_pos).2
    linarith only [hInt]
  linarith only [hNear,hCenter]

theorem left_terminal_endpoint {p : WienerCoeffs}
    (hp : ‖p-Path.left.center 24‖≤((Path.left.radius 24:ℝ)/(unit:ℝ))) :
    lanfordRealCoeffMap p 1≤ -(1:ℝ)/10^8 := by
  have hInt₀ : (10:ℤ)^8*(10*((Path.left.row 24).getD 0 0-unit)-Path.left.radius 24)≥10*unit := by
    decide +kernel
  have hInt : (10:ℝ)^8*(10*(((Path.left.row 24).getD 0 0:ℤ):ℝ)-10*(unit:ℝ)-
      (Path.left.radius 24:ℝ))≥10*(unit:ℝ) := by
    have h' : (10:ℝ)^8*(10*((((Path.left.row 24).getD 0 0:ℤ):ℝ) - (unit:ℝ))-
        (Path.left.radius 24:ℝ))≥10*(unit:ℝ) := by exact_mod_cast hInt₀
    linarith only [h']
  have hNear := (abs_le.mp (lanford_forward_endpoint_error hp)).2
  rw [Path.center_endpoint] at hNear
  have hCenter : (((Path.left.row 24).getD 0 0:ℤ):ℝ)/(unit:ℝ)-
      ((Path.left.radius 24:ℝ)/(unit:ℝ))/10≥1+(1:ℝ)/10^8 := by
    rw [div_div,show (unit:ℝ)*10=10*(unit:ℝ) by ring,←div_div,←sub_div]
    apply (le_div_iff₀ unitR_pos).2
    linarith only [hInt]
  linarith only [hNear,hCenter]

theorem right_terminal_endpoint {p : WienerCoeffs}
    (hp : ‖p-Path.right.center 24‖≤((Path.right.radius 24:ℝ)/(unit:ℝ))) :
    (1:ℝ)/10^8≤lanfordRealCoeffMap p 1 := by
  have hInt₀ : (10:ℤ)^8*(10*(unit-(Path.right.row 24).getD 0 0)-Path.right.radius 24)≥10*unit := by
    decide +kernel
  have hInt : (10:ℝ)^8*(10*(unit:ℝ)-10*(((Path.right.row 24).getD 0 0:ℤ):ℝ)-
      (Path.right.radius 24:ℝ))≥10*(unit:ℝ) := by
    have h' : (10:ℝ)^8*(10*((unit:ℝ)-(((Path.right.row 24).getD 0 0:ℤ):ℝ))-
        (Path.right.radius 24:ℝ))≥10*(unit:ℝ) := by exact_mod_cast hInt₀
    linarith only [h']
  have hNear := (abs_le.mp (lanford_forward_endpoint_error hp)).1
  rw [Path.center_endpoint] at hNear
  have hCenter : (((Path.right.row 24).getD 0 0:ℤ):ℝ)/(unit:ℝ)+
      ((Path.right.radius 24:ℝ)/(unit:ℝ))/10≤1-(1:ℝ)/10^8 := by
    rw [div_div,show (unit:ℝ)*10=10*(unit:ℝ) by ring,←div_div,←add_div]
    apply (div_le_iff₀ unitR_pos).2
    linarith only [hInt]
  linarith only [hNear,hCenter]

#print axioms Path.shared_ball
#print axioms Path.subset_midpoint
#print axioms midpoint_earlier_endpoint
#print axioms left_terminal_endpoint
#print axioms right_terminal_endpoint

end LanfordGrid.Depth32
end
end FeigenbaumTangency
