import Witness.EvenAnalyticSquareForm
import Witness.RegularSquareChart
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Polynomial Interval
noncomputable section

/-- At a nondegenerate analytic even maximum the derivative
in the squared coordinate is half the old curvature. -/
theorem even_analytic_regular_square_form_at_zero {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hEven : Function.Even f) (hMax : deriv (deriv f) 0 < 0) :
    ∃ W : ℝ → ℝ, AnalyticAt ℝ W 0 ∧ deriv W 0 = deriv (deriv f) 0 / 2 ∧
      deriv W 0 < 0 ∧ ∃ r > 0, EqOn f (fun x => W (x ^ 2)) (Metric.ball 0 r) := by
  obtain ⟨W, hW, r, hr, hAgree⟩ := even_analytic_square_form_at_zero hf hEven
  have hA : ∀ᶠ x in 𝓝 (0 : ℝ), AnalyticAt ℝ W (x ^ 2) := by
    have hC : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
    have hT : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
      have h' := (hC.continuousAt (x := (0 : ℝ))).tendsto
      simpa using h'
    exact hT.eventually hW.eventually_analyticAt
  have hD : deriv f =ᶠ[𝓝 0] fun x => (2 * x) * deriv W (x ^ 2) := by
    have hB : Metric.ball (0 : ℝ) r ∈ 𝓝 0 :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
    filter_upwards [hA, hB] with x hAx hx
    have hEq : f =ᶠ[𝓝 x] fun y => W (y ^ 2) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) fun y hy => hAgree hy
    rw [hEq.deriv_eq]
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2*x) x := by
      simpa using (hasDerivAt_id x).pow 2
    exact ((HasDerivAt.comp (h := fun y : ℝ => y ^ 2) x hAx.differentiableAt.hasDerivAt hsq).deriv).trans (mul_comm _ _)
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).pow 2
  have hs : HasDerivAt (fun y : ℝ => deriv W (y ^ 2)) 0 0 := by
    have h' : HasDerivAt (deriv W) (deriv (deriv W) 0) ((0:ℝ)^2) := by
      simpa using hW.deriv.differentiableAt.hasDerivAt
    simpa using HasDerivAt.comp (h := fun y : ℝ => y ^ 2) (0 : ℝ) h' hsq
  have hm : HasDerivAt (fun x : ℝ => (2 * x) * deriv W (x ^ 2)) (2 * deriv W 0) 0 := by
    simpa using (HasDerivAt.const_mul 2 (hasDerivAt_id (0 : ℝ))).mul hs
  have hW2 : deriv (deriv f) 0 = 2 * deriv W 0 := hD.deriv_eq.trans hm.deriv
  exact ⟨W, hW, by linarith, by linarith, r, hr, hAgree⟩

/-- Use the local even square germ across zero and the
ordinary positive square root away from zero. The resulting
map is analytic and regular on the full closed square interval. -/
theorem analytic_square_form_on_interval {F : ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F (Icc 0 1)) (hEven : Function.Even F)
    (hMax : deriv (deriv F) 0 < 0) (hDown : ∀ x ∈ Ioc 0 1, deriv F x < 0) :
    ∃ V : ℝ → ℝ, AnalyticOnNhd ℝ V (Icc 0 1) ∧
      (∀ u ∈ Icc 0 1, deriv V u < 0) ∧ (∀ x, V (x ^ 2) = F x) := by
  obtain ⟨W,hW,_,hWNeg,r,hr,hWsq⟩ := even_analytic_regular_square_form_at_zero
    (hF 0 (by norm_num)) hEven hMax
  let V := fun u => if u < 0 then W u else F (Real.sqrt u)
  have hWnear : V =ᶠ[𝓝 0] W := by
    have hR : Metric.ball (0:ℝ) (r ^ 2) ∈ 𝓝 0 :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
    filter_upwards [hR] with u hu
    by_cases h : u < 0
    · simp [V,h]
    · have h₀ : 0 ≤ u := le_of_not_gt h
      have hLt : u < r ^ 2 := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg h₀] using hu
      have hS : Real.sqrt u < r := by
        rw [← Real.sqrt_sq hr.le]
        exact Real.sqrt_lt_sqrt h₀ hLt
      have hB : Real.sqrt u ∈ Metric.ball 0 r := by
        simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (Real.sqrt_nonneg _)] using hS
      simpa [V,h,Real.sq_sqrt h₀] using hWsq hB
  have hPositiveEq (u : ℝ) (hu : 0 < u) : V =ᶠ[𝓝 u] (F ∘ Real.sqrt) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show u ∈ Ioi 0 from hu)] with v hv
    have hp : 0 < v := hv
    simp [V,not_lt_of_ge hp.le]
  refine ⟨V,?_,?_,?_⟩
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hp
    · exact hW.congr hWnear.symm
    · have hs : Real.sqrt u ∈ Icc (0:ℝ) 1 :=
        ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hu.2).trans_eq Real.sqrt_one⟩
      have hAS : AnalyticAt ℝ Real.sqrt u :=
        (contDiffAt_id.sqrt (show id u ≠ 0 from hp.ne')).analyticAt
      exact ((hF _ hs).comp hAS).congr (hPositiveEq u hp).symm
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hp
    · rwa [hWnear.deriv_eq]
    · have hs : Real.sqrt u ∈ Ioc (0:ℝ) 1 :=
        ⟨Real.sqrt_pos.2 hp,(Real.sqrt_le_sqrt hu.2).trans_eq Real.sqrt_one⟩
      have hd : HasDerivAt V (deriv F (Real.sqrt u) * (1/(2 * Real.sqrt u))) u :=
        (HasDerivAt.comp (h:=Real.sqrt) u
          (hF _ ⟨hs.1.le,hs.2⟩).differentiableAt.hasDerivAt (Real.hasDerivAt_sqrt hp.ne')).congr_of_eventuallyEq
          (hPositiveEq u hp)
      rw [hd.deriv]
      exact mul_neg_of_neg_of_pos (hDown _ hs) (by positivity [hs.1])
  · intro x
    rw [show V (x^2) = F (Real.sqrt (x^2)) by simp [V,not_lt_of_ge (sq_nonneg x)],
      Real.sqrt_sq_eq_abs]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),hEven x]

/-- Extend a regular analytic map on the closed square
interval without altering it on a collar. Interpolate its
negative derivative with the constant -1 and integrate. -/
theorem extend_regular_square_form {V : ℝ → ℝ}
    (hA : AnalyticOnNhd ℝ V (Icc 0 1)) (hD : ∀ u ∈ Icc 0 1, deriv V u < 0) :
    ∃ W : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder W ∧ AnalyticOnNhd ℝ W (Icc 0 1) ∧
      StrictAnti W ∧ (∀ u, deriv W u < 0) ∧
      ∃ ε > 0, EqOn W V (Icc (-ε) (1 + ε)) := by
  let G := {u : ℝ | AnalyticAt ℝ V u ∧ deriv V u < 0}
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hG : AnalyticAt ℝ V u ∧ deriv V u < 0 := hu
    exact (hG.1.eventually_analyticAt).and
      (hG.1.deriv.continuousAt.eventually_lt continuousAt_const hG.2)
  have hGsub : Icc (0:ℝ) 1 ⊆ G := fun u hu => ⟨hA u hu,hD u hu⟩
  obtain ⟨ε,hε,he⟩ := isCompact_Icc.exists_thickening_subset_open hGo hGsub
  let K := Icc (-(ε/2)) (1+ε/2)
  let O := Ioo (-ε) (1+ε)
  have hKO : K ⊆ O := by
    intro u hu
    exact ⟨by linarith only [hu.1,hε],by linarith only [hu.2,hε]⟩
  have h0 : (0:ℝ) ∈ K := ⟨by linarith only [hε],by linarith only [hε]⟩
  have hOG : O ⊆ G := by
    intro u hu
    apply he
    apply Metric.mem_thickening_iff.mpr
    by_cases h0' : u < 0
    · exact ⟨0,by norm_num,by rw [Real.dist_eq,sub_zero,abs_of_neg h0']; linarith only [hu.1]⟩
    · by_cases h1' : 1 < u
      · exact ⟨1,by norm_num,by
          rw [Real.dist_eq,abs_of_pos (by linarith only [h1'] : 0 < u-1)]
          linarith only [hu.2]⟩
      · exact ⟨u,⟨le_of_not_gt h0',le_of_not_gt h1'⟩,by simpa using hε⟩
  obtain ⟨ρ,hρ,_,hρO,hρRange,hρK⟩ := exists_interval_plateau isCompact_Icc ⟨0,h0⟩ hKO
  let d := fun u => ρ u * deriv V u - (1-ρ u)
  have hds : ContDiff ℝ shapeSmoothOrder d := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    by_cases hu : u ∈ tsupport ρ
    · have hg : AnalyticAt ℝ V u ∧ deriv V u < 0 := hOG (hρO hu)
      exact (hρ.contDiffAt.mul (hg.1.deriv.contDiffAt.of_le le_top)).sub
        (contDiffAt_const.sub hρ.contDiffAt)
    · have heq : d =ᶠ[𝓝 u] fun _ => (-1:ℝ) := by
        filter_upwards [isClosed_tsupport ρ |>.isOpen_compl.mem_nhds hu] with v hv
        have h0' : ρ v=0 := notMem_support.mp (fun hh => hv (subset_tsupport ρ hh))
        simp [d,h0']
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hdneg (u : ℝ) : d u < 0 := by
    rcases eq_or_lt_of_le (hρRange u).1 with hz | hp
    · simp [d,←hz]
    · have hs : u ∈ tsupport ρ := subset_tsupport ρ hp.ne'
      have hVn : AnalyticAt ℝ V u ∧ deriv V u < 0 := hOG (hρO hs)
      have hn := mul_neg_of_pos_of_neg hp hVn.2
      have hq : 0 ≤ 1-ρ u := sub_nonneg.mpr (hρRange u).2
      dsimp [d]
      linarith only [hn,hq]
  let W := fun u => V 0 + ∫ x in 0..u, d x
  have hdcont : Continuous d := hds.continuous
  have hdW (u : ℝ) : HasDerivAt W (d u) u := by
    exact (intervalIntegral.integral_hasDerivAt_right (hdcont.intervalIntegrable _ _)
      hdcont.aestronglyMeasurable.stronglyMeasurableAtFilter hdcont.continuousAt).const_add (V 0)
  have hWder : deriv W = d := funext fun u => (hdW u).deriv
  have hWs : ContDiff ℝ shapeSmoothOrder W := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hdW x).differentiableAt,?_⟩
    rwa [hWder]
  have hWV : EqOn W V K := by
    intro u hu
    have hBound : uIcc 0 u ⊆ K := uIcc_subset_Icc h0 hu
    have hD' (x : ℝ) (hx : x ∈ uIcc 0 u) : HasDerivAt V (d x) x := by
      have hx' := hBound hx
      have hh : ρ x = 1 := hρK hx'
      have hVn : AnalyticAt ℝ V x ∧ deriv V x < 0 := hOG (hKO hx')
      have eqd : d x = deriv V x := by simp [d,hh]
      exact eqd.symm ▸ hVn.1.differentiableAt.hasDerivAt
    change V 0 + (∫ x in 0..u, d x) = V u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD' (hdcont.intervalIntegrable _ _)]
    ring
  have hWA : AnalyticOnNhd ℝ W (Icc 0 1) := by
    intro u hu
    have hin : u ∈ Ioo (-(ε/2)) (1+ε/2) :=
      ⟨by linarith only [hu.1,hε],by linarith only [hu.2,hε]⟩
    apply (hA u hu).congr
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hin) fun v hv =>
      (hWV (Ioo_subset_Icc_self hv)).symm
  have hWneg : ∀ u, deriv W u < 0 := by simpa only [hWder] using hdneg
  exact ⟨W,hWs,hWA,strictAnti_of_deriv_neg fun u => hWneg u,hWneg,ε/2,by linarith,hWV⟩

/-- Construct the complete regular squared chart directly
from an even analytic branch with a quadratic tip. -/
theorem square_chart_from_analytic_branch {F : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hFA : AnalyticOnNhd ℝ F (Icc 0 1)) (hEven : Function.Even F)
    (hF0 : F 0 = 1) (hF1 : F 1 = -a)
    (hMax : deriv (deriv F) 0 < 0) (hDown : ∀ x ∈ Ioc 0 1, deriv F x < 0) :
    ∃ W ψ U : ℝ → ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a := by
  obtain ⟨V,hVA,hVD,hVsq⟩ := analytic_square_form_on_interval hFA hEven hMax hDown
  obtain ⟨W,hWs,hWA,hAnti,hD,ε,hε,hWV⟩ := extend_regular_square_form hVA hVD
  have hK0 : (0:ℝ) ∈ Icc (-ε) (1+ε) := ⟨by linarith,by linarith⟩
  have hK1 : (1:ℝ) ∈ Icc (-ε) (1+ε) := ⟨by linarith,by linarith⟩
  have hW0 : W 0=1 := by rw [hWV hK0,← hF0]; simpa using hVsq 0
  have hW1 : W 1= -a := by rw [hWV hK1,← hF1]; simpa using hVsq 1
  let R := Real.sqrt (1+ε)
  have hR : 1 < R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hSquare : EqOn F (fun x => W (x^2)) (Ioo (-R) R) := by
    intro x hx
    have habs : |x| < R := abs_lt.mpr hx
    have hsq : x^2 < 1+ε := by
      have hh := pow_lt_pow_left₀ habs (abs_nonneg x) (by norm_num : (2:ℕ)≠0)
      rwa [sq_abs,show R^2 = 1+ε from Real.sq_sqrt (by linarith)] at hh
    change F x = W (x^2)
    rw [hWV (show x^2 ∈ Icc (-ε) (1+ε) from ⟨by linarith [sq_nonneg x],hsq.le⟩),hVsq]
  obtain ⟨ψ,U,hC,hB⟩ := regular_square_chart_and_right_branch ha ha₁ hR hF hEven hWs hWA
    hAnti hD hW0 hW1 hSquare
  exact ⟨W,ψ,U,hC,hB⟩

/-- Signed analytic tangency no longer assumes an auxiliary
squared map or its inverse. The explicitly stated normal
detection, transport and continuity remain hypotheses. -/
theorem exists_signed_analytic_tangency_of_analytic_branch
    {F : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hF : ContDiff ℝ shapeSmoothOrder F) (hFA : AnalyticOnNhd ℝ F (Icc 0 1))
    (hEven : Function.Even F) (hF0 : F 0 = 1) (hF1 : F 1 = -a) (hFa : a < F a)
    (hMax : deriv (deriv F) 0 < 0) (hDown : ∀ x ∈ Ioc 0 1, deriv F x < 0)
    {K : Set ℝ} (hOne : 1∈K) (hScale : MapsTo (fun x => -a*x) K K) (hDyn : MapsTo F K K)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hSupport : K⊆normalTestSupport ell)
    (hEq : ∀ f g, EqOn f g (Icc (-a) 1) → ell f=ell g)
    (hTang : ∀ ψ, TangencyRightBranch F ψ a →
      ∀ v b, PositiveOddDirection F ψ (Icc (-a) 1) v b → ell v=ell b)
    (r : ℕ) {B : ℝ} (hB : 0 ≤ B) (hEll : JetBoundedNormal ell r (Icc (-a) 1) B)
    {d : ℝ} (hd : d≠0) :
    ∃ W ψ U : ℝ→ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a ∧
      ∃ (p : ℝ[X]) (b : ℝ→ℝ), PositiveOddDirection F ψ (Icc (-a) 1) (fun x => p.eval x) b ∧
        AnalyticOnNhd ℝ b (Icc (-a) 1) ∧ ell ((fun x => p.eval x)-b)=0 ∧
        0 < d*ell (velocityBracket (fun x => p.eval x) b) := by
  obtain ⟨W,ψ,U,hC,hB'⟩ := square_chart_from_analytic_branch ha ha₁ hF hFA hEven hF0 hF1 hMax hDown
  exact ⟨W,ψ,U,hC,hB',hB'.exists_signed_analytic_tangency hC hFa hOne hScale hDyn ell hSupport
    hEq (hTang ψ hB') r hB hEll hd⟩

#print axioms even_analytic_regular_square_form_at_zero
#print axioms analytic_square_form_on_interval
#print axioms extend_regular_square_form
#print axioms square_chart_from_analytic_branch
#print axioms exists_signed_analytic_tangency_of_analytic_branch

end
end FeigenbaumTangency
