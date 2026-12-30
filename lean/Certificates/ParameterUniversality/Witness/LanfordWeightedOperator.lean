import Witness.LanfordWienerOperator
import Witness.LanfordResidualCertificate

namespace FeigenbaumTangency

open scoped ENNReal NNReal BigOperators
open Set Filter Function
noncomputable section

/-- Lanford's norm weights the constant H coefficient by
ten. Store that weighted coordinate in the original
complete coefficient space. -/
def lanfordUnweight (p : WienerCoeffs) : WienerCoeffs :=
  p+wienerConst (-((9:ℝ)/10)*p 0)

def lanfordWeight (H : WienerCoeffs) : WienerCoeffs :=
  H+wienerConst (9*H 0)

@[simp] theorem lanfordUnweight_zero (p : WienerCoeffs) : lanfordUnweight p 0=p 0/10 := by
  change p 0+wienerMonomial 0 (-((9:ℝ)/10)*p 0) 0=_
  rw [wienerMonomial_apply,if_pos rfl]
  ring

@[simp] theorem lanfordUnweight_tail (p : WienerCoeffs) (n : ℕ) :
    lanfordUnweight p (n+1)=p (n+1) := by
  change p (n+1)+wienerMonomial 0 (-((9:ℝ)/10)*p 0) (n+1)=_
  rw [wienerMonomial_apply,if_neg (by omega),add_zero]

@[simp] theorem lanfordWeight_zero (H : WienerCoeffs) : lanfordWeight H 0=10*H 0 := by
  change H 0+wienerMonomial 0 (9*H 0) 0=_
  rw [wienerMonomial_apply,if_pos rfl]
  ring

@[simp] theorem lanfordWeight_tail (H : WienerCoeffs) (n : ℕ) :
    lanfordWeight H (n+1)=H (n+1) := by
  change H (n+1)+wienerMonomial 0 (9*H 0) (n+1)=_
  rw [wienerMonomial_apply,if_neg (by omega),add_zero]

theorem lanford_unweight_weight (H : WienerCoeffs) : lanfordUnweight (lanfordWeight H)=H := by
  apply lp.ext
  funext n
  cases n <;> simp

def lanfordWeightedNewton (p : WienerCoeffs) : WienerCoeffs :=
  lanfordWeight (lanfordWienerNewton (lanfordUnweight p))

theorem lanfordWeightedNewton_fixed_implies_return_fixed {p : WienerCoeffs}
    (hp : lanfordWeightedNewton p=p) :
    lanfordWienerReturn (lanfordUnweight p)=lanfordUnweight p := by
  have hh := congrArg lanfordUnweight hp
  rw [lanfordWeightedNewton,lanford_unweight_weight] at hh
  exact lanfordWienerNewton_fixed_implies_return_fixed hh

def lanfordWeightedCenter : WienerCoeffs :=
  wienerOf (fun n => match n with | 0 => lanfordCenterU | n+1 => lanfordCenterTail n) (by
    apply (summable_nat_add_iff 1).mp
    exact lanfordCenterTail_norm_summable)

@[simp] theorem lanfordWeightedCenter_zero : lanfordWeightedCenter 0=lanfordCenterU := rfl

@[simp] theorem lanfordWeightedCenter_tail (n : ℕ) :
    lanfordWeightedCenter (n+1)=lanfordCenterTail n := rfl

theorem lanford_enclosure_of_weighted_dist {p : WienerCoeffs}
    (hp : dist p lanfordWeightedCenter ≤ (6:ℝ)/10000) :
    LanfordCoefficientEnclosure (p 0) (fun n => p (n+1)) := by
  have hs := wiener_abs_tail_summable (p-lanfordWeightedCenter)
  have hh := wiener_norm_tail_eq (p-lanfordWeightedCenter)
  rw [dist_eq_norm,hh] at hp
  exact ⟨by simpa only [lp.coeFn_sub,Pi.sub_apply,lanfordWeightedCenter_tail] using hs,
    by simpa only [lp.coeFn_sub,Pi.sub_apply,lanfordWeightedCenter_zero,lanfordWeightedCenter_tail]
      using hp⟩

theorem lanfordUnweight_domain_of_weighted_dist {p : WienerCoeffs}
    (hp : dist p lanfordWeightedCenter ≤ (6:ℝ)/10000) :
    LanfordWienerDomain (lanfordUnweight p) := by
  obtain ⟨hlo,hhi,_,ht⟩ := (lanford_enclosure_of_weighted_dist hp).coarse
  exact ⟨by simpa using hlo.le,by simpa using hhi.le,by simpa using ht.le⟩

theorem lanfordUnweight_eval {z : ℝ} (hz : |z|≤1) (p : WienerCoeffs) :
    wienerEval z (lanfordUnweight p)=lanfordSeries (p 0) (fun n => p (n+1)) z := by
  unfold wienerEval lanfordSeries
  rw [(wienerEval_terms_summable (lanfordUnweight p) hz).tsum_eq_zero_add]
  simp only [pow_zero,mul_one,lanfordUnweight_zero,lanfordUnweight_tail]

theorem lanfordUnweight_real_old {p : WienerCoeffs} {x : ℝ} (hx : |x|≤1) :
    lanfordWienerRealMap (lanfordUnweight p) x=lanfordRawMap (p 0) (fun n => p (n+1)) x := by
  have hsq : x^2≤1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs,one_pow] using hh
  have hZ : |(x^2-1)/(5/2)|≤1 := by
    rw [abs_le]
    exact ⟨by linarith only [sq_nonneg x],by linarith only [hsq]⟩
  rw [lanfordWienerRealMap,lanfordWienerSquaredEval,lanfordUnweight_eval hZ,lanfordRawMap]

/-- A fixed point of the actual weighted operator in the
corrected ball has the real branch, repeller, exact fixed
equation, and complete Cantor dynamics needed downstream. -/
theorem lanford_real_dynamics_of_weighted_fixed_point {p : WienerCoeffs}
    (hp : dist p lanfordWeightedCenter ≤ (6:ℝ)/10000) (hFix : lanfordWeightedNewton p=p) :
    ∃ F a ψ W U q, LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q ∧
      (∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) ∧
      Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) := by
  let H := lanfordUnweight p
  have hD := lanfordUnweight_domain_of_weighted_dist hp
  have ht := lanfordWeightedNewton_fixed_implies_return_fixed hFix
  obtain ⟨F,a,ψ,W,U,q,B⟩ := (lanford_enclosure_of_weighted_dist hp).exists_branch_setup
  have hScale : lanfordWienerScale H=a := by
    rw [lanfordWienerScale,show H=lanfordUnweight p from rfl,lanfordUnweight_zero,B.scale_formula]
  have hOld : Icc (-a) 1 ⊆ Icc (-1:ℝ) 1 := fun x hx =>
    ⟨by linarith only [hx.1,B.branch.scale_lt_one],hx.2⟩
  have hEq (x : ℝ) (hx : x∈Icc (-1) 1) : F x=lanfordWienerRealMap H x :=
    (B.agrees_near_old x hx).eq_of_nhds.trans (lanfordUnweight_real_old (abs_le.mpr hx)).symm
  have hRaw (x : ℝ) (hx : x∈Icc (-a) 1) :
      lanfordRawMap (p 0) (fun n => p (n+1)) (lanfordRawMap (p 0) (fun n => p (n+1)) (-a*x))=
        -a*lanfordRawMap (p 0) (fun n => p (n+1)) x := by
    have hSMap := (scale_branch_maps B.branch.scale_pos B.branch.scale_lt_one).1.mono_right
      (scale_branch_maps B.branch.scale_pos B.branch.scale_lt_one).2
    have hS := hOld (hSMap hx)
    have hFx : lanfordWienerRealMap H (-a*x)∈Icc (-1:ℝ) 1 := by
      rw [←hEq _ hS]
      exact hOld (B.chart.old_mapsTo hS)
    have hReal := lanfordWienerReturn_fixed_equation hD ht (abs_le.mpr (hOld hx))
    dsimp only at hReal
    rw [hScale,lanfordUnweight_real_old (abs_le.mpr hFx),
      lanfordUnweight_real_old (abs_le.mpr hS),lanfordUnweight_real_old (abs_le.mpr (hOld hx))] at hReal
    exact hReal
  exact ⟨F,a,ψ,W,U,q,B,B.fixed_equation_of_raw hRaw,B.cantor_of_raw_fixed_equation hRaw⟩

/-- The checked repair reduces existence and real dynamics
to two quantitative bounds on the actual weighted operator. -/
theorem exists_lanford_real_dynamics_of_weighted_contraction
    (hLip : LipschitzOnWith ((9:ℝ≥0)/10) lanfordWeightedNewton
      (Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)))
    (hMove : dist (lanfordWeightedNewton lanfordWeightedCenter) lanfordWeightedCenter ≤ (59:ℝ)/1000000) :
    ∃ p : WienerCoeffs, dist p lanfordWeightedCenter ≤ (6:ℝ)/10000 ∧
      lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q ∧
        (∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) ∧
        Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) := by
  obtain ⟨p,hp,hFix⟩ := lanford_fixed_point_of_repaired_displacement _ _ hLip hMove
  exact ⟨p,hp,hFix,lanford_real_dynamics_of_weighted_fixed_point hp hFix⟩

#print axioms lanford_enclosure_of_weighted_dist
#print axioms lanford_real_dynamics_of_weighted_fixed_point
#print axioms exists_lanford_real_dynamics_of_weighted_contraction

end
end FeigenbaumTangency
