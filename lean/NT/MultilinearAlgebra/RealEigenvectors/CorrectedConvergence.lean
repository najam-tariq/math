import NT.MultilinearAlgebra.RealEigenvectors.Correction

open Filter Set
open scoped Topology BigOperators

namespace Qi.RealConstruction

theorem correctedQuotient_smooth {m : ℕ} (hm : Even m) {x : R3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (correctedQuotient m) x :=
  ((smooth_mvEval _).of_le le_top).contDiffAt.div
    ((smooth_approximationDenominator m).of_le le_top).contDiffAt
    (approximationDenominator_pos hm hx).ne'

private theorem correction_inputs_smooth {m : ℕ} (hm : Even m) (b : JetIndex)
    {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (interpolationApproximation b.1 b.2 m) x :=
  smooth_approximation (interpolationChartData b.1 b.2).U (interpolationChartData b.1 b.2).V hm hx

theorem interpolationApproximation_jet_bounded {s : Set R3} (hs : IsCompact s)
    (hzero : (0:R3) ∉ s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m in evenOrders, ∀ b : JetIndex, ∀ x ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (interpolationApproximation b.1 b.2 m) x‖ ≤ C := by
  classical
  have hne (x : R3) (hx : x ∈ s) : x ≠ 0 := fun e => hzero (e ▸ hx)
  have hbound (b : JetIndex) := compact_local_derivative_bound hs
    (fun x hx => smooth_interpolation b.1 (tangent b.1 b.2) (hne x hx))
  choose B hB hBj using hbound
  let C := 1+∑ b, B b
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => zero_le_one.trans (hB b))
  refine ⟨C,hC,?_⟩
  rw [eventually_evenOrders]
  have he := Filter.eventually_all.2 (fun b : JetIndex =>
    interpolationApproximation_uniform_c2_on_compact b.1 b.2 hs hzero 0 (by norm_num : (0:ℝ) < 1))
  filter_upwards [he] with m hm hmEven b x hx k hk
  have hg := smooth_interpolation b.1 (tangent b.1 b.2) (hne x hx)
  have ha := correction_inputs_smooth hmEven b (hne x hx)
  have heq := fun_iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast hk))
    (ha.of_le (by exact_mod_cast hk))
  have herr := hm b hmEven x hx k hk
  rw [pow_zero,one_mul,heq] at herr
  let V := iteratedFDeriv ℝ k (interpolation b.1 (tangent b.1 b.2)) x
  let A := iteratedFDeriv ℝ k (interpolationApproximation b.1 b.2 m) x
  change ‖A‖ ≤ C
  have hC' : B b ≤ ∑ b, B b :=
    Finset.single_le_sum (fun b _ => zero_le_one.trans (hB b)) (Finset.mem_univ b)
  calc
    ‖A‖ = ‖(A-V)+V‖ := by rw [sub_add_cancel]
    _ ≤ ‖A-V‖+‖V‖ := norm_add_le _ _
    _ ≤ 1+B b := by rw [norm_sub_rev]; exact add_le_add herr.le (hBj b x hx k hk)
    _ ≤ C := by dsimp [C]; linarith

/-- The corrected quotient from Section 3 converges through two ambient
derivatives on every compact subset of punctured space. -/
theorem correctedQuotient_uniform_c2_on_compact {s : Set R3} (hs : IsCompact s)
    (hzero : (0:R3) ∉ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in evenOrders, ∀ x ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y => transportedScore y-correctedQuotient m y) x‖ < ε := by
  obtain ⟨C,hC,hgj⟩ := interpolationApproximation_jet_bounded hs hzero
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let δ := ε/(24*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmβ : ∀ᶠ m in evenOrders, ∀ a : JetIndex, |jetCorrection m a| < δ := by
    apply Filter.eventually_all.2
    intro a
    have ht := tendsto_pi_nhds.mp jetCorrection_tendsto a
    exact (Metric.tendsto_nhds.mp ht δ hδ).mono fun _ hm => by
      simpa [Real.dist_eq] using hm
  have href := eventually_evenOrders.mpr (referenceApproximation_uniform_c2_on_compact hs hzero 0
    (half_pos hε))
  have hEven : ∀ᶠ m in evenOrders, Even m :=
    eventually_evenOrders.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [hgj,hmβ,href,hEven] with m hgj hβ href hm x hx k hk
  have hne : x ≠ 0 := fun e => hzero (e ▸ hx)
  let E : R3 → ℝ := fun y => transportedScore y-referenceApproximation m y
  let term (b : JetIndex) (y : R3) := jetCorrection m b * interpolationApproximation b.1 b.2 m y
  let S : R3 → ℝ := fun y => ∑ b, term b y
  have hr : ContDiffAt ℝ 2 (referenceApproximation m) x :=
    smooth_approximation referenceChartData.U referenceChartData.V hm hne
  have hEs := ((smooth_transportedScore hne).of_le (show (2:WithTop ℕ∞) ≤ ⊤ from le_top)).sub hr
  have hTs (b : JetIndex) : ContDiffAt ℝ 2 (term b) x :=
    contDiffAt_const.mul (correction_inputs_smooth hm b hne)
  have hSs : ContDiffAt ℝ 2 S x := ContDiffAt.sum fun b _ => hTs b
  have heq : (fun y => transportedScore y-correctedQuotient m y) = fun y => E y+S y := by
    funext y
    rw [correctedQuotient_eq]
    dsimp [E,S,term]
    ring
  rw [heq,fun_iteratedFDeriv_add_apply (hEs.of_le (by exact_mod_cast hk))
    (hSs.of_le (by exact_mod_cast hk))]
  have hsum : ‖iteratedFDeriv ℝ k S x‖ ≤ 6*δ*C := by
    dsimp [S]
    rw [iteratedFDeriv_fun_sum_apply (fun b _ => (hTs b).of_le (by exact_mod_cast hk))]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _b : JetIndex, δ*C := by
        apply Finset.sum_le_sum
        intro b _
        change ‖iteratedFDeriv ℝ k (fun y => jetCorrection m b • interpolationApproximation b.1 b.2 m y) x‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply' ((correction_inputs_smooth hm b hne).of_le
          (by exact_mod_cast hk)),norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hβ b).le (hgj b x hx k hk) (norm_nonneg _) hδ.le
      _ = _ := by simp [JetIndex,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,mul_assoc]
  refine (norm_add_le _ _).trans_lt ?_
  have hre : ‖iteratedFDeriv ℝ k E x‖ < ε/2 := by simpa [E] using href x hx k hk
  have heval : 6*δ*C=ε/4 := by
    dsimp [δ]
    field_simp [hC₀.ne']
    ring
  rw [heval] at hsum
  linarith

#print axioms correctedQuotient_uniform_c2_on_compact

end Qi.RealConstruction
