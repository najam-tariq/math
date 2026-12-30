import Witness.AnalyticTangencyApproximation

namespace FeigenbaumTangency

open Set Filter Function Polynomial
open scoped Topology Polynomial
noncomputable section

/-- The monomial reference direction has a smooth and analytic
pushed representative, with strictly positive residual velocity
on the entire physical interval including its endpoints. -/
theorem TangencyRightBranch.positive_polynomial_baseline
    {F ψ W U : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1) (hFa : a < F a) :
    ∃ (p : ℝ[X]) (b : ℝ→ℝ),
      PositiveOddDirection F ψ (Icc (-a) 1) (fun x => p.eval x) b ∧
      AnalyticOnNhd ℝ b (Icc (-a) 1) := by
  have ha := R.scale_pos
  have ha₁ := R.scale_lt_one
  have h0 : (0:ℝ) ∈ Icc (-a) 1 := ⟨neg_nonpos.mpr ha.le,zero_le_one⟩
  let q := ψ 0
  have hqI : q ∈ Icc (0:ℝ) 1 := (R.inverse_data 0 h0).1
  have hqVal : F q=0 := (R.inverse_data 0 h0).2
  have haq : a < q := by
    by_contra hn
    have hh := R.decreasing.antitoneOn hqI ⟨ha.le,ha₁.le⟩ (le_of_not_gt hn)
    rw [hqVal] at hh
    exact (not_lt_of_ge hh) (ha.trans hFa)
  have hdCont := R.smoothF.continuous_deriv (by simp [shapeSmoothOrder])
  obtain ⟨x₀,hx₀,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨q,left_mem_Icc.mpr hqI.2⟩
    hdCont.abs.continuousOn
  let m := |deriv F x₀|
  have hm : 0 < m := abs_pos.mpr (R.branch_deriv x₀ ⟨ha.trans (haq.trans_le hx₀.1),hx₀.2⟩).ne
  have hψpos (y : ℝ) (hy : y ∈ Icc (-a) 1) : 0 ≤ ψ y := (R.inverse_data y hy).1.1
  have hψD (y : ℝ) (hy : y ∈ Icc (-a) 1) : deriv F (ψ y) ≤ 0 := by
    rcases (R.inverse_data y hy).1.1.eq_or_lt with h|h
    · rw [←h,deriv_zero_of_even C.evenF]
    · exact (R.branch_deriv _ ⟨h,(R.inverse_data y hy).1.2⟩).le
  have hψL (y : ℝ) (hy : y ∈ Icc (-a) (0:ℝ)) : q ≤ ψ y ∧ deriv F (ψ y) ≤ -m := by
    have hy' : y ∈ Icc (-a) 1 := ⟨hy.1,hy.2.trans zero_le_one⟩
    obtain ⟨hψI,hψVal⟩ := R.inverse_data y hy'
    have hq : q ≤ ψ y := by
      by_contra hn
      have hh := R.decreasing hψI hqI (lt_of_not_ge hn)
      rw [hqVal,hψVal] at hh
      exact (not_lt_of_ge hy.2) hh
    have hneg := R.branch_deriv _ ⟨(ha.trans haq).trans_le hq,hψI.2⟩
    have h := hMin ⟨hq,hψI.2⟩
    change m ≤ |deriv F (ψ y)| at h
    rw [abs_of_neg hneg] at h
    exact ⟨hq,by linarith only [h]⟩
  obtain ⟨j,hPos⟩ := exists_positive_monomial_direction F ψ ha haq hm hψpos hψD hψL
  let p : ℝ[X] := X^(2*j+1)
  have hEval : (fun x => p.eval x)=oddMonomial j := by
    funext x
    simp [p,oddMonomial]
  have hOdd : IsOddField (fun x => p.eval x) := by
    rw [hEval]
    intro x
    exact (show Odd (2*j+1) from ⟨j,rfl⟩).neg_pow x
  obtain ⟨b,hb,hAnalytic,hPush⟩ := C.polynomial_push p hOdd
  have hp : ContDiff ℝ shapeSmoothOrder (fun x => p.eval x) := by
    rw [hEval]
    exact contDiff_id.pow _
  refine ⟨p,b,⟨hp,hb,hOdd,hPush,?_⟩,hAnalytic⟩
  intro x hx
  have h := hPush hx
  rw [hEval] at h
  rw [congrFun hEval x,h,pushOddField_apply]
  exact hPos x hx

/-- Either sign of analytic normal acceleration is realized
by an odd polynomial and its analytic branch push, with the
multiplicative velocity remaining strictly positive. This is
conditional on the square chart and smoothly transported normal,
but not on continuity of the push at the turning value. -/
theorem TangencyRightBranch.exists_signed_analytic_tangency
    {F ψ W U : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1) (hFa : a < F a)
    {K : Set ℝ} (hOne : 1 ∈ K) (hScale : MapsTo (fun x => -a*x) K K) (hDyn : MapsTo F K K)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hSupport : K⊆normalTestSupport ell)
    (hEq : ∀ f g, EqOn f g (Icc (-a) 1) → ell f=ell g)
    (hTang : ∀ v b, PositiveOddDirection F ψ (Icc (-a) 1) v b → ell v=ell b)
    (r : ℕ) {B : ℝ} (hB : 0 ≤ B) (hEll : JetBoundedNormal ell r (Icc (-a) 1) B)
    {d : ℝ} (hd : d≠0) :
    ∃ (p : ℝ[X]) (b : ℝ→ℝ), PositiveOddDirection F ψ (Icc (-a) 1) (fun x => p.eval x) b ∧
      AnalyticOnNhd ℝ b (Icc (-a) 1) ∧ ell ((fun x => p.eval x)-b)=0 ∧
      0 < d*ell (velocityBracket (fun x => p.eval x) b) := by
  obtain ⟨p,b,hBase,_⟩ := R.positive_polynomial_baseline C hFa
  obtain ⟨v₀,b₀,hOld,_,hSign⟩ :=
    R.exists_signed_smooth_tangency hOne hScale hDyn ell hSupport hEq hBase hTang hd
  have hI : Icc (-a) (1:ℝ)⊆Icc (-1) 1 :=
    Icc_subset_Icc_left (neg_le_neg R.scale_lt_one.le)
  exact C.polynomialize_signed_direction hI ell r hB hEll hOld hSign hTang

#print axioms TangencyRightBranch.positive_polynomial_baseline
#print axioms TangencyRightBranch.exists_signed_analytic_tangency

end
end FeigenbaumTangency
