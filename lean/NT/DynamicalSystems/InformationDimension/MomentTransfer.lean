import Mathlib

open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace FOY
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The two nonnegative variances of X±sY give a scaled bound
on covariance, without a separate square-root calculation. -/
theorem scaled_covariance_bound {X Y : Ω→ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {s : ℝ} (_hs : 0 ≤ s) :
    2*s*|cov[X,Y;μ]|  ≤  Var[X;μ]+s^2*Var[Y;μ] := by
  have hplus := variance_nonneg (X+s • Y) μ
  have hminus := variance_nonneg (X+(-s) • Y) μ
  rw [variance_add hX (hY.const_smul s),covariance_smul_right,variance_smul] at hplus
  rw [variance_add hX (hY.const_smul (-s)),covariance_smul_right,variance_smul] at hminus
  by_cases h : 0 ≤ cov[X,Y;μ]
  · rw [abs_of_nonneg h]
    nlinarith only [hminus]
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith only [hplus]

/-- A uniformly bounded error second moment contributes only
O(r²) to variance when the principal variance is of order r⁴.
The mean and variance are those of the actual sum. -/
theorem transfer_variance {X Y : Ω→ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (base : ℝ) {r γ D V : ℝ} (hr : 1 ≤ r) (_hγ : 0 ≤ γ) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hSig : |Var[X;μ]-γ*r^4| ≤ D) (hErr : (∫ ω,(Y ω)^2 ∂μ) ≤ V) :
    |Var[fun ω => base + (X ω+Y ω);μ]-γ*r^4| ≤ (γ+2*D+2*V)*r^2 := by
  have hy : Var[Y;μ] ≤ V := (variance_le_expectation_sq hY.aestronglyMeasurable).trans hErr
  have hy₀ := variance_nonneg Y μ
  have hxx : Var[X;μ] ≤ γ*r^4+D := by linarith only [(abs_le.mp hSig).2]
  have hr2 : 1 ≤ r^2 := one_le_pow₀ hr
  have hr4 : 1 ≤ r^4 := one_le_pow₀ hr
  have hc := scaled_covariance_bound hX hY (sq_nonneg r)
  have hcoef : 2*|cov[X,Y;μ]| ≤ (γ+D+V)*r^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<r^2 by positivity)).mp
    calc
      _  ≤  Var[X;μ]+(r^2)^2*Var[Y;μ] := by nlinarith only [hc]
      _  ≤  γ*r^4+D+r^4*V := by
        rw [show (r^2)^2=r^4 by ring]
        exact add_le_add hxx (mul_le_mul_of_nonneg_left hy (by positivity))
      _  ≤  _ := by nlinarith only [mul_le_mul_of_nonneg_left hr4 hD]
  change |Var[fun ω => base+(X+Y) ω; μ]-γ*r^4|≤_
  rw [variance_const_add (hX.add hY).aestronglyMeasurable,variance_add hX hY]
  have he : Var[X;μ]+2*cov[X,Y;μ]+Var[Y;μ]-γ*r^4 =
    (Var[X;μ]-γ*r^4)+(2*cov[X,Y;μ]+Var[Y;μ]) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add hSig (abs_add_le _ _)).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hy₀]
  nlinarith only [hcoef,hy,mul_le_mul_of_nonneg_left hr2 (add_nonneg hD hV)]

theorem transfer_mean {X Y : Ω→ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (base : ℝ) {M : ℝ} (hx : (∫ ω, X ω ∂μ)=0) (hy : |∫ ω,Y ω ∂μ| ≤ M) :
    |(∫ ω, base+(X ω+Y ω) ∂μ)-base| ≤ M := by
  have hXi := hX.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hYi := hY.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  change |(∫ ω, base+(X+Y) ω ∂μ)-base|≤M
  rw [integral_add (integrable_const base) (hXi.add hYi),integral_const]
  change |μ.real univ • base + (∫ ω,(X+Y) ω ∂μ)-base|≤M
  change |μ.real univ • base + (∫ ω,X ω+Y ω ∂μ)-base|≤M
  rw [integral_add hXi hYi,hx]
  simpa using hy

#print axioms transfer_mean
#print axioms transfer_variance

end
end FOY
