import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section

private theorem diagonal_series_term (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (x : ℝ) :
    p n (fun _ => x)=x^n*p n (fun _ => 1) := by
  rw [show (fun _ : Fin n => x)=(fun _ : Fin n => x • (1:ℝ)) by funext i; simp]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

/-- The even analytic germ at the turning point is analytic in
the squared variable. The new series uses the even coefficients,
and its radius is bounded below by the square of a smaller old
radius. -/
theorem even_analytic_square_form_at_zero {f : ℝ→ℝ}
    (ha : AnalyticAt ℝ f 0) (hEven : Function.Even f) :
    ∃ (W : ℝ→ℝ), AnalyticAt ℝ W 0 ∧ ∃ r>0,
      EqOn f (fun x => W (x^2)) (Metric.ball 0 r) := by
  obtain ⟨p,r,hp⟩ := ha
  let L : ℝ→L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hF : f ∘ L=f := funext hEven
  have hF' : HasFPowerSeriesAt f p (L 0) := by simpa [L] using hp.hasFPowerSeriesAt
  have hNeg := hF'.compContinuousLinearMap
  rw [hF] at hNeg
  have hSeries := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hNeg
  let c (n : ℕ) := p n (fun _ => 1)
  have hcoeff (n : ℕ) (hn : Odd n) : c n=0 := by
    have h := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q n (fun _ => 1)) hSeries
    change c n=p n (fun _ => (-1:ℝ)) at h
    rw [diagonal_series_term, hn.neg_one_pow] at h
    change c n=(-1:ℝ)*c n at h
    linarith only [h]
  obtain ⟨δ,hδ,hδr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hδ₀ : 0 < δ := by exact_mod_cast hδ
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (fun n => c (2*n))
  have hInj : Injective (fun n : ℕ => 2*n) := by
    intro a b h
    change 2*a=2*b at h
    omega
  have hqSum : Summable (fun n => ‖q n‖ * ((δ^2:ℝ≥0):ℝ)^n) := by
    have hs := (p.summable_norm_mul_pow (hδr.trans_le hp.r_le)).comp_injective hInj
    apply hs.of_nonneg_of_le
    · intro n
      positivity
    · intro n
      simp only [q,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_pow,←pow_mul]
      have hle : ‖c (2*n)‖≤‖p (2*n)‖ := (p (2*n)).le_opNorm (fun _ => (1:ℝ)) |>.trans_eq
        (by simp)
      exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hqRad : ((δ^2:ℝ≥0):ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable hqSum
  have hqpos : 0<q.radius := (by positivity : (0:ℝ≥0∞)<((δ^2:ℝ≥0):ℝ≥0∞)).trans_le hqRad
  refine ⟨q.sum,q.analyticOnNhd _ (Metric.mem_eball_self hqpos),δ,hδ₀,?_⟩
  intro x hx
  have hxr : x∈Metric.eball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hx
    rw [Metric.mem_eball,edist_zero_right,Real.enorm_eq_ofReal_abs]
    have hlt : ENNReal.ofReal |x| < ENNReal.ofReal (δ:ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (show (0:ℝ)<(δ:ℝ) from hδ₀)).mpr hx
    exact (by simpa only [ENNReal.ofReal_coe_nnreal] using hlt :
      ENNReal.ofReal |x| < (δ:ℝ≥0∞)).trans hδr
  have he : f x=p.sum x := by simpa only [zero_add] using hp.sum hxr
  change f x=q.sum (x^2)
  rw [he]
  have hsum : (∑' n, p (2*n) (fun _ => x))=p.sum x := by
    unfold FormalMultilinearSeries.sum
    apply hInj.tsum_eq (f:=fun n => p n (fun _ => x))
    intro n hn
    rcases Nat.even_or_odd n with h|h
    · rcases h with ⟨k,hk⟩
      exact ⟨k,by change 2*k=n; omega⟩
    · exfalso
      exact hn (by
        change p n (fun _ => x)=0
        rw [diagonal_series_term]
        change x^n*c n=0
        rw [hcoeff n h,mul_zero])
  rw [←hsum,show q.sum (x^2)=∑' n, c (2*n) • (x^2)^n from FormalMultilinearSeries.ofScalars_sum_eq _ _]
  apply tsum_congr
  intro n
  rw [diagonal_series_term, pow_mul]
  exact mul_comm _ _

#print axioms even_analytic_square_form_at_zero

end
end FeigenbaumTangency
