import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Connected

open Set Filter Function FormalMultilinearSeries
open scoped Topology NNReal ENNReal
noncomputable section
namespace FeigenbaumTangency

/-- An ordinary real primitive of a real analytic germ is real analytic. -/
theorem analyticAt_of_analyticAt_deriv {F : ℝ → ℝ} {x : ℝ}
    (hF : Differentiable ℝ F) (hA : AnalyticAt ℝ (deriv F) x) :
    AnalyticAt ℝ F x := by
  let c := fun n : ℕ => iteratedDeriv n (deriv F) x / n.factorial
  let p := FormalMultilinearSeries.ofScalars ℝ c
  obtain ⟨r,hp⟩ := hA.hasFPowerSeriesAt
  obtain ⟨R,hR0,hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hR : (0:ℝ) < (R:ℝ) := by exact_mod_cast (show 0 < R by exact_mod_cast hR0)
  have hs : Summable (fun n : ℕ => ‖c n‖*(R:ℝ)^n) := by
    simpa only [p,FormalMultilinearSeries.ofScalars_norm] using
      p.summable_norm_mul_pow (hRr.trans_le hp.r_le)
  let a := fun n : ℕ => c n / (n+1 : ℝ)
  let q := FormalMultilinearSeries.ofScalars ℝ a
  have hqR : (R:ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_summable_norm
    refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    rw [show ‖q n‖ = ‖a n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖c n / (n+1 : ℝ)‖ ≤ ‖c n‖
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact le_add_of_nonneg_left (by positivity))
  let G := fun y => F x+(y-x)*q.sum (y-x)
  have hqa : AnalyticAt ℝ q.sum 0 :=
    q.analyticOnNhd 0 (by rw [Metric.mem_eball,edist_self]; exact hR0.trans_le hqR)
  have hShift : AnalyticAt ℝ (fun y : ℝ => y-x) x := analyticAt_id.sub analyticAt_const
  have hG : AnalyticAt ℝ G x := by
    have hqa' : AnalyticAt ℝ q.sum (x-x) := by simpa using hqa
    exact analyticAt_const.add (hShift.mul (hqa.comp_of_eq' hShift (sub_self x)))
  let T := Metric.ball x (R:ℝ)
  let f := fun (n : ℕ) (y : ℝ) => a n*(y-x)^(n+1)
  let f' := fun (n : ℕ) (y : ℝ) => c n*(y-x)^n
  have hfx (n : ℕ) : f n x=0 := by simp [f]
  have hGform (y : ℝ) : G y = F x + ∑' n, f n y := by
    change F x+(y-x)*q.sum (y-x)=_
    rw [show q.sum (y-x)=∑' n, a n • (y-x)^n from FormalMultilinearSeries.ofScalars_sum_eq _ _,
      ←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    simp [f,pow_succ,smul_eq_mul]
    ring
  have hD (n : ℕ) (y : ℝ) (_ : y ∈ T) : HasDerivAt (f n) (f' n y) y := by
    have ht : HasDerivAt (fun z : ℝ => z-x) 1 y := (hasDerivAt_id y).sub_const _
    have hd := HasDerivAt.const_mul (a n) (ht.pow (n+1))
    convert hd using 1
    simp [f',a]
    field_simp
  have hB (n : ℕ) (y : ℝ) (hy : y ∈ T) : ‖f' n y‖ ≤ ‖c n‖*(R:ℝ)^n := by
    rw [show ‖f' n y‖ = ‖c n‖*|y-x|^n by simp [f',norm_mul,norm_pow,Real.norm_eq_abs]]
    have ht : |y-x| < (R:ℝ) := by simpa [T,Metric.mem_ball,Real.dist_eq] using hy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht.le _) (norm_nonneg _)
  have hxT : x∈T := Metric.mem_ball_self hR
  have hEqD (y : ℝ) (hy : y∈T) : deriv F y = deriv G y := by
    have hd := hasDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
      (Metric.isPreconnected_ball (x:=x) (r:=(R:ℝ))) hD hB hxT (by simp [hfx]) hy
    have hd' := hd.const_add (F x)
    have hEq : (fun z => F x + ∑' n, f n z)=G := (funext hGform).symm
    rw [hEq] at hd'
    rw [hd'.deriv]
    have hz : y-x∈Metric.eball (0:ℝ) r := by
      rw [Metric.mem_eball,edist_zero_right,Real.enorm_eq_ofReal_abs]
      have ht : |y-x| < (R:ℝ) := by simpa [T,Metric.mem_ball,Real.dist_eq] using hy
      exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr ht).trans
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hRr)
    have hSum := hp.sum hz
    rw [show x+(y-x)=y by ring] at hSum
    exact hSum.trans (by
      change p.sum (y-x)=_
      rw [show p.sum (y-x)=∑' n, c n • (y-x)^n from FormalMultilinearSeries.ofScalars_sum_eq _ _]
      simp only [f',smul_eq_mul])
  have hGeq : EqOn F G T := Metric.isOpen_ball.eqOn_of_deriv_eq Metric.isPreconnected_ball
    hF.differentiableOn (fun y hy => by
      have hd := hasDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
        (Metric.isPreconnected_ball (x:=x) (r:=(R:ℝ))) hD hB hxT (by simp [hfx]) hy
      rw [funext hGform]
      exact (hd.const_add _).differentiableAt.differentiableWithinAt)
    hEqD hxT (by simp [G])
  exact hG.congr (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxT) fun y hy => (hGeq hy).symm)

#print axioms analyticAt_of_analyticAt_deriv
end FeigenbaumTangency
