import Witness.LanfordWorkingTube
import Witness.LanfordSharedForwardTube

namespace FeigenbaumTangency
open Set
namespace LanfordGrid
noncomputable section

/-- An operator bound can be reused on any rounded input ball
contained in the checked operator ball. -/
theorem ForwardGridTube.opNorm_le_of_enclosing_grid {t T : ForwardGridTube}
    {k : ℕ} {L : ℤ}
    (hCover : (Ball.exact (subRaw t.coeff T.coeff)).weightedSize+t.error≤T.error)
    (hGuards : T.WideGuards k) (hL : 2≤L)
    (hCols : ∀ j<16, T.columnSizeAt k j≤L*unit) :
    ∀ q, t.Contains q → ‖fderiv ℝ lanfordWeightedReturn q‖≤(L:ℝ) := by
  intro q hq
  have hSub := Point.tube_subset_of_check hCover
  have hq' : q∈Metric.closedBall t.center ((t.error:ℝ)/(unit:ℝ)) := by
    simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hq
  have hT : T.Contains q := by
    simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hSub hq'
  exact T.opNorm_le_at hT hGuards hL hCols

/-- The integers in a bulk cell can encode an exact rational
half-width, including cells whose width is not a unit fraction. -/
theorem ForwardGridTube.affineStep_at_fraction_grid {t : ForwardGridTube} {w v v' : Row}
    {n k : ℕ} {m q L e e' : ℤ} (hm : 0 ≤ m) (hq : 0 < q)
    (hL : 0 ≤ L) (hGuard : t.WideGuards k)
    (hOp : ∀ u, t.Contains u → ‖fderiv ℝ lanfordWeightedReturn u‖≤(L:ℝ))
    (hPoint : Point.StepCheck n t.coeff w)
    (hWide : m*(Ball.exact v).weightedSize+q*e ≤ q*t.error)
    (hBudget : q*(L*e+10*(Point.value n t.coeff).radius)+m*t.directionErrorAt k v v' ≤ q*e') :
    LanfordAffineStep t.center (Point.weightedRow v) (Point.weightedRow w) (Point.weightedRow v')
      ((m:ℝ)/(q:ℝ)) ((t.error:ℝ)/(unit:ℝ)) ((e:ℝ)/(unit:ℝ)) ((e':ℝ)/(unit:ℝ))
      (L:ℝ) (10*((Point.value n t.coeff).radius:ℝ)/(unit:ℝ))
        ((t.directionErrorAt k v v':ℝ)/(unit:ℝ)) := by
  have hContain (u : WienerCoeffs) (hu : u∈Metric.closedBall t.center ((t.error:ℝ)/(unit:ℝ))) :
      t.Contains u := by simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hu
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hmR : 0≤(m:ℝ)/(q:ℝ) := div_nonneg (by exact_mod_cast hm) hqR.le
  refine ⟨fun u hu => t.domain_at (hContain u hu) hGuard,
    fun u hu => hOp u (hContain u hu),
    fun u hu => t.directionErrorAt_sound (hContain u hu) hGuard v v',
    hPoint.residual_to n,?_,?_,by exact_mod_cast hL⟩
  · have hv := Ball.weightedSize_sound (Ball.exact_sound v)
    change ‖Point.weightedRow v‖≤((Ball.exact v).weightedSize:ℝ)/(unit:ℝ) at hv
    apply (add_le_add (mul_le_mul_of_nonneg_left hv hmR) (le_rfl : (e:ℝ)/(unit:ℝ)≤_)).trans
    have hI : (m:ℝ)*((Ball.exact v).weightedSize:ℝ)+(q:ℝ)*(e:ℝ)≤(q:ℝ)*(t.error:ℝ) := by
      exact_mod_cast hWide
    have h := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hI hqR.le) unitR_pos.le
    convert h using 1 <;> field_simp [hqR.ne',unitR_pos.ne']
  · have hI : (q:ℝ)*((L:ℝ)*(e:ℝ)+10*((Point.value n t.coeff).radius:ℝ))+
        (m:ℝ)*(t.directionErrorAt k v v':ℝ)≤(q:ℝ)*(e':ℝ) := by exact_mod_cast hBudget
    have h := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hI hqR.le) unitR_pos.le
    convert h using 1 <;> field_simp [hqR.ne',unitR_pos.ne']

#print axioms ForwardGridTube.opNorm_le_of_enclosing_grid
#print axioms ForwardGridTube.affineStep_at_fraction_grid

end
end LanfordGrid
end FeigenbaumTangency
