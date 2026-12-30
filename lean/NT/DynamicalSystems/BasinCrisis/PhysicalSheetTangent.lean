import NT.DynamicalSystems.BasinCrisis.PhysicalSmoothZeroSheet
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace BasinCrisis

open Filter Function
open scoped Topology BoundedContinuousFunction
noncomputable section

/-- The derivative transverse to the normalized sheet remains
expanding, with the same lower bound as the transverse secants. -/
theorem PhysicalSmoothZeroSheet.transverse_derivative {L : PhysicalSheetInput→LiftState}
    {w τ : ℝ} (s : PhysicalSmoothZeroSheet L w τ) (hL : ContDiff ℝ 3 L) :
    ∃ c : ℝ, 1 < c ∧ ∀ z : PhysicalSheetCenter,
      c ≤ (fderiv ℝ (sheetCoordinateMap (physicalSheetMap L) s.graph) (z,0) (0,1)).2 := by
  let T := sheetCoordinateMap (physicalSheetMap L) s.graph
  have hT : Differentiable ℝ T := (s.straightened hL).1.differentiable (by norm_num)
  obtain ⟨c,hc,hm⟩ := s.transverse_secant
  refine ⟨c,hc,fun z => ?_⟩
  let M := ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ
  have hbase : HasDerivAt (fun x : ℝ => (z,x)) ((0,1) : PhysicalSheetInput) 0 :=
    (hasDerivAt_const 0 z).prodMk (by simpa only [id_eq] using (hasDerivAt_id 0))
  have hforward : HasDerivAt (fun x : ℝ => M (T (z,x))) (M ((fderiv ℝ T (z,0)) (0,1))) 0 :=
    M.hasFDerivAt.comp_hasDerivAt 0 (((hT (z,0)).hasFDerivAt).comp_hasDerivAt 0 hbase)
  have hmono : Monotone (fun x : ℝ => M (T (z,x))-c*x) := by
    intro x y hxy
    have hh := hm z x y hxy
    change c*(y-x) ≤ M (T (z,y))-M (T (z,x)) at hh
    dsimp only
    linarith
  have hh := (hforward.sub ((hasDerivAt_id 0).const_mul c)).nonneg_of_monotone hmono
  change 0 ≤ (fderiv ℝ T (z,0) (0,1)).2-c*1 at hh
  change c ≤ (fderiv ℝ T (z,0) (0,1)).2
  linarith

/-- Any derivative orbit over the actual normalized sheet with
bounded transverse component is tangent to the sheet. This applies
even when its tangential component has not been bounded. -/
theorem PhysicalSmoothZeroSheet.bounded_transverse_orbit_tangent {L : PhysicalSheetInput→LiftState}
    {w τ : ℝ} (s : PhysicalSmoothZeroSheet L w τ) (hL : ContDiff ℝ 3 L)
    (z : ℕ→PhysicalSheetCenter) (v : ℕ→PhysicalSheetInput) (C : ℝ)
    (hv : ∀ n, (v (n+1)).2 =
      (fderiv ℝ (sheetCoordinateMap (physicalSheetMap L) s.graph) (z n,0) (v n)).2)
    (hB : ∀ n, |(v n).2| ≤ C) :
    ∀ n, (v n).2=0 := by
  let T := sheetCoordinateMap (physicalSheetMap L) s.graph
  obtain ⟨c,hc,hcD⟩ := s.transverse_derivative hL
  have hzD := (s.straightened hL).2.2
  have hscalar (n : ℕ) :
      (v (n+1)).2 = (v n).2 * (fderiv ℝ T (z n,0) (0,1)).2 := by
    rw [hv]
    let D := fderiv ℝ T (z n,0)
    change (D (v n)).2 = (v n).2*(D (0,1)).2
    have hdecomp : v n = ((v n).1,0) + (v n).2 • ((0,1):PhysicalSheetInput) := by
      apply Prod.ext
      · change (v n).1 = (v n).1+(v n).2 • (0:PhysicalSheetCenter)
        simp
      · change (v n).2 = 0+(v n).2*1
        ring
    have he := congrArg (fun p : PhysicalSheetInput => p.2) (congrArg D hdecomp)
    rw [map_add,map_smul] at he
    change (D (v n)).2=(D ((v n).1,0)).2+(v n).2*(D (0,1)).2 at he
    rw [show (D ((v n).1,0)).2=0 from hzD _ _,zero_add] at he
    exact he
  let d (n : ℕ) := |(v n).2|
  have hStep (n : ℕ) : c*d n ≤ d (n+1) := by
    change c*|(v n).2| ≤ |(v (n+1)).2|
    have hpos : 0 ≤ (fderiv ℝ T (z n,0) (0,1)).2 := (by linarith : 0 ≤ c).trans (hcD (z n))
    rw [hscalar,abs_mul,abs_of_nonneg hpos,mul_comm c]
    exact mul_le_mul_of_nonneg_left (hcD (z n)) (abs_nonneg _)
  have hAll (n i : ℕ) : c^i*d n ≤ d (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ c)
      calc
        c^(i+1)*d n = c*(c^i*d n) := by rw [pow_succ]; ring
        _ ≤ c*d (n+i) := hh
        _ ≤ d (n+(i+1)) := hStep (n+i)
  intro n
  by_contra hn
  have hd : 0 < d n := abs_pos.mpr hn
  have htop : Tendsto (fun i : ℕ => c^i) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hc
  obtain ⟨i,hi⟩ := (htop.eventually (eventually_gt_atTop (C/d n))).exists
  exact ((div_lt_iff₀ hd).mp hi).not_ge ((hAll n i).trans (hB (n+i)))

/-- In particular, a genuine derivative orbit with bounded
transverse coordinates is tangent. -/
theorem PhysicalSmoothZeroSheet.bounded_linear_orbit_tangent {L : PhysicalSheetInput→LiftState}
    {w τ : ℝ} (s : PhysicalSmoothZeroSheet L w τ) (hL : ContDiff ℝ 3 L)
    (z : ℕ→PhysicalSheetCenter) (v : ℕ→PhysicalSheetInput) (C : ℝ)
    (hv : ∀ n, v (n+1) =
      fderiv ℝ (sheetCoordinateMap (physicalSheetMap L) s.graph) (z n,0) (v n))
    (hB : ∀ n, |(v n).2| ≤ C) : ∀ n, (v n).2=0 :=
  s.bounded_transverse_orbit_tangent hL z v C (fun n => congrArg Prod.snd (hv n)) hB

#print axioms PhysicalSmoothZeroSheet.bounded_transverse_orbit_tangent
#print axioms PhysicalSmoothZeroSheet.transverse_derivative
#print axioms PhysicalSmoothZeroSheet.bounded_linear_orbit_tangent

end
end BasinCrisis
