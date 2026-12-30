import NT.MultilinearAlgebra.RealEigenvectors.Gluing

open Filter Set MvPolynomial
open scoped Topology BigOperators

namespace Qi.RealConstruction

theorem eval_homogeneous_scale {P : MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hP : P.IsHomogeneous m) (x : R3) (r : ℝ) :
    eval (r • x) P=r^m*eval x P := by
  simp only [MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← hP.degree_eq_sum_deg_support ha]
  ring

theorem approximationDenominator_scale (m : ℕ) (x : R3) (r : ℝ) :
    approximationDenominator m (r • x)=r^m*approximationDenominator m x := by
  simp only [approximationDenominator,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem approximation_scale (U V : (i : Fin 3) → ChartPolynomial i) {m : ℕ}
    (hN : (approximationNumerator U V m).IsHomogeneous m) (x : R3) {r : ℝ} (hr : r ≠ 0) :
    approximation U V m (r • x)=approximation U V m x := by
  rw [approximation,approximation,eval_homogeneous_scale hN,approximationDenominator_scale,
    mul_div_mul_left _ _ (pow_ne_zero _ hr)]

theorem smooth_approximation (U V : (i : Fin 3) → ChartPolynomial i) {m : ℕ} (hm : Even m)
    {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (approximation U V m) x :=
  ((smooth_mvEval _).of_le le_top).contDiffAt.div
    ((smooth_approximationDenominator m).of_le le_top).contDiffAt (approximationDenominator_pos hm hx).ne'

private theorem jet_smul_map_le (r D : ℝ) (hr : |r| ≤ D) (hD : 0 ≤ D)
    (x : R3) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y : R3 => r • y) x‖ ≤ D := by
  let L : R3 →L[ℝ] R3 := r • ContinuousLinearMap.id ℝ R3
  have he : (fun y : R3 => r • y) = L := rfl
  rw [he]
  interval_cases k
  · rw [norm_iteratedFDeriv_one,ContinuousLinearMap.fderiv]
    calc
      ‖L‖ = |r| * ‖ContinuousLinearMap.id ℝ R3‖ := by
        simp only [L,norm_smul,Real.norm_eq_abs]
      _ ≤ _ := by
        have hI : ‖ContinuousLinearMap.id ℝ R3‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
        simpa using mul_le_mul hr hI (norm_nonneg _) hD
  · rw [← norm_iteratedFDeriv_fderiv (n := 1)]
    have hl : fderiv ℝ (L : R3 → R3) = fun _ => L := funext fun _ => L.fderiv
    rw [hl,iteratedFDeriv_const_of_ne (by decide : (1:ℕ) ≠ 0),Pi.zero_apply,norm_zero]
    exact hD

/-- The uniform estimate extends to every set bounded away from the origin.
At each evaluation point rescale by a fixed scalar; no differentiability of
the maximum-coordinate normalization is used. -/
theorem fermatApproximation_uniform_c2_away_zero {g : R3 → ℝ} (d : RationalChartData g)
    {s : Set R3} {a : ℝ} (ha : 0 < a) (hs : ∀ x ∈ s, a ≤ ‖x‖)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ s, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => g y-approximation d.U d.V m y) x‖ < ε := by
  let D := max 1 a⁻¹
  have hD : 1 ≤ D := le_max_left _ _
  have hDp := zero_lt_one.trans_le hD
  let δ := ε/(4*D^2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := approximationNumerator_homogeneous d.U d.V
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N,
    fermatApproximation_uniform_c2 d p hδ] with m hm hmN hg hme x hx k hk
  have hm₀ : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnorm : 0 < ‖x‖ := ha.trans_le (hs x hx)
  let r := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr hnorm
  have hrD : |r| ≤ D := by
    rw [abs_of_pos hr]
    exact (inv_anti₀ ha (hs x hx)).trans (le_max_right _ _)
  let e : R3 → ℝ := fun y => g y-approximation d.U d.V m y
  let L : R3 → R3 := fun y => r • y
  have hx' : L x ∈ unitBoundary := by
    change ‖r • x‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ hnorm.ne'
  have hL : ContDiffAt ℝ 2 L x := by dsimp [L]; fun_prop
  have he : ContDiffAt ℝ 2 e (L x) := (d.smooth _ (unitBoundary_ne_zero hx')).sub
    (smooth_approximation d.U d.V hme (unitBoundary_ne_zero hx'))
  have heq : e ∘ L=e := by
    funext y
    simp only [Function.comp_apply,e,L,d.scale y r hr.ne',
      approximation_scale d.U d.V (hN m hmN) y hr.ne']
  let C := δ/(m:ℝ)^p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCb (l : ℕ) (hl : l ≤ 2) : ‖iteratedFDeriv ℝ l e (L x)‖ ≤ C := by
    apply (le_div_iff₀ (pow_pos hm₀ _)).mpr
    rw [mul_comm]
    exact (hg hme (L x) hx' l hl).le
  have h := norm_jet_comp_two hL he hC hD hk hCb (jet_smul_map_le r D hrD hDp.le x)
  rw [heq] at h
  calc
    _ ≤ (m:ℝ)^p*(2*C*D^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ε/2 := by
      dsimp [C,δ]
      field_simp [hm₀.ne',hDp.ne']
      ring
    _ < ε := half_lt_self hε

theorem fermatApproximation_uniform_c2_on_compact {g : R3 → ℝ} (d : RationalChartData g)
    {s : Set R3} (hs : IsCompact s) (hn : (0 : R3) ∉ s) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ s, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => g y-approximation d.U d.V m y) x‖ < ε := by
  by_cases he : s.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn he continuous_norm.continuousOn
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr (fun e => hn (e ▸ hx))
    exact fermatApproximation_uniform_c2_away_zero d hnorm (fun y hy => hmin hy) p hε
  · simp [Set.not_nonempty_iff_eq_empty.mp he]

theorem referenceApproximation_uniform_c2_on_compact {s : Set R3} (hs : IsCompact s)
    (hn : (0 : R3) ∉ s) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ s, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => transportedScore y-referenceApproximation m y) x‖ < ε :=
  fermatApproximation_uniform_c2_on_compact referenceChartData hs hn p hε

theorem interpolationApproximation_uniform_c2_on_compact (i : Fin 3) (j : Fin 2)
    {s : Set R3} (hs : IsCompact s) (hn : (0 : R3) ∉ s) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ s, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k
        (fun y => interpolation i (tangent i j) y-interpolationApproximation i j m y) x‖ < ε :=
  fermatApproximation_uniform_c2_on_compact (interpolationChartData i j) hs hn p hε

#print axioms approximation_scale
#print axioms fermatApproximation_uniform_c2_on_compact
#print axioms referenceApproximation_uniform_c2_on_compact
#print axioms interpolationApproximation_uniform_c2_on_compact

end Qi.RealConstruction
