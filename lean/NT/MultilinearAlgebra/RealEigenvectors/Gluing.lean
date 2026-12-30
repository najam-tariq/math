import NT.MultilinearAlgebra.RealEigenvectors.LocalJets
import NT.MultilinearAlgebra.RealEigenvectors.GluingInputs

open Filter Set MvPolynomial
open scoped BigOperators Topology

namespace Qi.RealConstruction

noncomputable def RationalChartData.termError {g : R3 → ℝ} (d : RationalChartData g)
    (i : Fin 3) (m : ℕ) (x : R3) : ℝ :=
  x i^m*g x-eval x (chartLift m (chartTrunc (d.U i) (d.V i) m))

theorem termError_smooth {g : R3 → ℝ} (d : RationalChartData g) (i : Fin 3) (m : ℕ)
    {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (d.termError i m) x :=
  (((contDiff_apply ℝ ℝ i).pow m).contDiffAt.mul (d.smooth x hx)).sub
    ((smooth_mvEval _).of_le le_top).contDiffAt

private theorem small_weight_rate {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (p : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^p*((m:ℝ)+1)^2*r^(m-2)) atTop (𝓝 0) := by
  have ht := (tendsto_off_box_rate (B := 1) (by norm_num) hr0 hr1 0 0 (p+2)).const_mul 4
  simp only [one_pow,mul_one,zero_mul,mul_zero,add_zero,Nat.sub_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm₁ : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₂ : (m:ℝ)+1 ≤ 2*(m:ℝ) := by linarith
  calc
    _ ≤ (m:ℝ)^p*(2*(m:ℝ))^2*r^(m-2) := by gcongr
    _ = _ := by rw [pow_add]; ring

theorem termError_small_uniform {g : R3 → ℝ} (d : RationalChartData g)
    (i : Fin 3) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ unitBoundary, |x i| ≤ 3/4 → ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (d.termError i m) x‖ < ε := by
  obtain ⟨C,hC,hg⟩ := compact_local_derivative_bound unitBoundary_compact
    (fun x hx => d.smooth x (unitBoundary_ne_zero hx))
  have hCn : 0 < C := zero_lt_one.trans_le hC
  let r : ℝ := 3/4
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hδ : 0 < ε/(8*C) := div_pos hε (by positivity)
  filter_upwards
    [chartLift_trunc_small_uniform_c2 (d.U i) (d.V i) hr0 hr1 p (half_pos hε),
      Metric.tendsto_nhds.mp (small_weight_rate hr0 hr1 p) _ hδ]
    with m hl hs x hx hi k hk
  let w : R3 → ℝ := fun y => (y i)^m
  let W : ℝ := ((m:ℝ)+1)^2*r^(m-2)
  let L : R3 → ℝ := fun y => eval y (chartLift m (chartTrunc (d.U i) (d.V i) m))
  have hw : ContDiffAt ℝ 2 w x := ((contDiff_apply ℝ ℝ i).pow m).contDiffAt
  have hgs := d.smooth x (unitBoundary_ne_zero hx)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hb := norm_jet_mul_at hw hgs hW hCn.le
    (fun l hl => jet_coordinate_pow i x hr0.le hr1.le hi le_rfl hl) (hg x hx) hk
  have hs' : (m:ℝ)^p*W < ε/(8*C) := by
    exact (le_abs_self _).trans_lt (by simpa [W,Real.dist_eq,mul_assoc] using hs)
  have htail : (m:ℝ)^p*‖iteratedFDeriv ℝ k L x‖ < ε/2 :=
    hl x (unitBoundary_box hx) hi k hk
  have hwt : (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => w y*g y) x‖ < ε/2 := by
    calc
      _ ≤ (m:ℝ)^p*(4*W*C) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 4*C*((m:ℝ)^p*W) := by ring
      _ < _ := by
        have he := (lt_div_iff₀ (by positivity : 0 < (8:ℝ)*C)).mp hs'
        linarith
  have h₁ : ContDiffAt ℝ k (fun y => w y*g y) x := (hw.mul hgs).of_le (by exact_mod_cast hk)
  have h₂ : ContDiffAt ℝ k L x := ((smooth_mvEval _).of_le le_top).contDiffAt
  change (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => w y*g y-L y) x‖ < ε
  rw [fun_iteratedFDeriv_sub_apply h₁ h₂]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans_lt ?_
  rw [mul_add]
  linarith

private theorem termError_large_eq {g : R3 → ℝ} (d : RationalChartData g)
    (i : Fin 3) (m : ℕ) (hd : (chartTrunc (d.U i) (d.V i) m).totalDegree ≤ m)
    {x : R3} (hi : x i ≠ 0) :
    d.termError i m x =
      (x i)^m*(eval (chartRatio i x) (d.U i)/eval (chartRatio i x) (d.V i)-
        eval (chartRatio i x) (chartTrunc (d.U i) (d.V i) m)) := by
  rw [RationalChartData.termError,chartLift_eval _ hd x hi]
  rw [d.eval_chart,chartRatio_recover i hi,d.scale _ _ (inv_ne_zero hi),mul_sub]
  rfl

theorem termError_large_uniform {g : R3 → ℝ} (d : RationalChartData g)
    (i : Fin 3) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ largeRegion i, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (d.termError i m) x‖ < ε := by
  obtain ⟨D,hD,hq⟩ := compact_local_derivative_bound (largeRegion_compact i)
    (fun x hx => smooth_chartRatio i (largeRegion_ne_zero_coord hx))
  have hDp := zero_lt_one.trans_le hD
  let δ := ε/(64*D^2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ((max ((d.U i).totalDegree+1) ((d.V i).totalDegree+2))^2),
    chartTrunc_uniform_c2 (d.U i) (d.V i) (d.den_ge_one i) (p+2) hδ]
    with m hm hd htr x hx k hk
  have hm₁ : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm₁
  have hdeg := (chartTrunc_degree_lt (d.U i) (d.V i) hd).le
  have hxi := largeRegion_ne_zero_coord hx
  let C := δ/(m:ℝ)^(p+2)
  have hCp : 0 < C := by dsimp [C]; positivity
  let q := chartRatio i
  let f : ChartVec i → ℝ := fun y => eval y (d.U i)/eval y (d.V i)-
    eval y (chartTrunc (d.U i) (d.V i) m)
  let w : R3 → ℝ := fun y => (y i)^m
  have hf : ContDiffAt ℝ 2 f (q x) := by
    have he : ∀ y, eval y (d.V i) ≠ 0 := fun y => (zero_lt_one.trans_le (d.den_ge_one i y)).ne'
    exact (((smooth_mvEval _).div (smooth_mvEval _) he).sub (smooth_mvEval _)).contDiffAt.of_le le_top
  have hw : ContDiffAt ℝ 2 w x := ((contDiff_apply ℝ ℝ i).pow m).contDiffAt
  have hqf : ContDiffAt ℝ 2 q x := smooth_chartRatio i hxi
  have hf' (l : ℕ) (hl : l ≤ 2) : ‖iteratedFDeriv ℝ l f (q x)‖ ≤ C := by
    have h := htr (q x) (chartRatio_box hx.1 hx.2) l hl
    apply (le_div_iff₀ (pow_pos hm₀ _)).mpr
    rw [mul_comm]
    exact h.le
  have hcmp (l : ℕ) (hl : l ≤ 2) : ‖iteratedFDeriv ℝ l (f ∘ q) x‖ ≤ 2*C*D^2 :=
    norm_jet_comp_two hqf hf hCp.le hD hl hf' (fun j _ hj => hq x hx j hj)
  have hb := norm_jet_mul_at hw (hf.comp x hqf) (by positivity : 0 ≤ ((m:ℝ)+1)^2)
    (by positivity : 0 ≤ 2*C*D^2)
    (fun l hl => by simpa [w] using
      jet_coordinate_pow i x zero_le_one le_rfl (unitBoundary_box hx.1 i) le_rfl hl) hcmp hk
  have heq : d.termError i m =ᶠ[𝓝 x] fun y => w y*(f ∘ q) y := by
    have hcont : ContinuousAt (fun y : R3 => y i) x :=
      (contDiff_apply ℝ ℝ i (n := 2)).continuous.continuousAt
    filter_upwards [hcont.eventually_ne hxi] with y hy
    exact termError_large_eq d i m hdeg hy
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hM : ((m:ℝ)+1)^2 ≤ (2*(m:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    _ ≤ (m:ℝ)^p*(4*((m:ℝ)+1)^2*(2*C*D^2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (m:ℝ)^p*(4*(2*(m:ℝ))^2*(2*C*D^2)) := by gcongr
    _ = 32*D^2*δ := by
      dsimp [C]
      rw [pow_add]
      field_simp [hm₀.ne']
      ring
    _ < ε := by
      dsimp [δ]
      have hD2 : D^2 ≠ 0 := pow_ne_zero _ hDp.ne'
      have he : 32*D^2*(ε/(64*D^2))=ε/2 := by field_simp [hD2]; ring
      rw [he]
      exact half_lt_self hε

theorem termError_uniform {g : R3 → ℝ} (d : RationalChartData g)
    (i : Fin 3) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ unitBoundary, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (d.termError i m) x‖ < ε := by
  filter_upwards [termError_small_uniform d i p hε, termError_large_uniform d i p hε] with m hs hl x hx k hk
  by_cases hi : (3/4:ℝ) ≤ |x i|
  · exact hl x ⟨hx,hi⟩ k hk
  · exact hs x hx (le_of_lt (lt_of_not_ge hi)) k hk

noncomputable def RationalChartData.numeratorError {g : R3 → ℝ}
    (d : RationalChartData g) (m : ℕ) (x : R3) : ℝ :=
  approximationDenominator m x*g x-eval x (approximationNumerator d.U d.V m)

theorem numeratorError_eq_sum {g : R3 → ℝ} (d : RationalChartData g) (m : ℕ) :
    d.numeratorError m = fun x => ∑ i, d.termError i m x := by
  funext x
  simp only [RationalChartData.numeratorError,RationalChartData.termError,
    approximationDenominator,approximationNumerator,map_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem numeratorError_smooth {g : R3 → ℝ} (d : RationalChartData g) (m : ℕ)
    {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (d.numeratorError m) x :=
  (((smooth_approximationDenominator m).of_le le_top).contDiffAt.mul (d.smooth x hx)).sub
    ((smooth_mvEval _).of_le le_top).contDiffAt

theorem numeratorError_uniform {g : R3 → ℝ} (d : RationalChartData g)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ unitBoundary, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (d.numeratorError m) x‖ < ε := by
  let δ := ε/4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have he := Filter.eventually_all.2 (fun i : Fin 3 => termError_uniform d i p hδ)
  filter_upwards [he] with m hm x hx k hk
  rw [numeratorError_eq_sum,iteratedFDeriv_fun_sum_apply (fun i _ =>
    (termError_smooth d i m (unitBoundary_ne_zero hx)).of_le (by exact_mod_cast hk))]
  calc
    _ ≤ (m:ℝ)^p*∑ i : Fin 3, ‖iteratedFDeriv ℝ k (d.termError i m) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ _i : Fin 3, δ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hm i x hx k hk).le
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,δ]
      linarith

/-- Uniform C² approximation by the full Fermat quotient on the sup-norm
unit surface, considering its ambient derivatives on the punctured space. -/
theorem fermatApproximation_uniform_c2 {g : R3 → ℝ} (d : RationalChartData g)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ unitBoundary, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => g y-approximation d.U d.V m y) x‖ < ε := by
  let δ := ε/4608
  have hδ : 0 < δ := div_pos hε (by norm_num)
  filter_upwards [eventually_ge_atTop 1,numeratorError_uniform d (p+4) hδ]
    with m hm he hmEven x hx k hk
  have hm₁ : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm₁
  let D := approximationDenominator m
  let v : R3 → ℝ := fun y => 1/D y
  let C := δ/(m:ℝ)^(p+4)
  let M : ℝ := 3*((m:ℝ)+1)^2
  have hCn : 0 ≤ C := by dsimp [C]; positivity
  have hM : 1 ≤ M := by
    have hb : 1 ≤ ((m:ℝ)+1)^2 := one_le_pow₀ (by linarith)
    dsimp [M]
    linarith
  have hD : ContDiffAt ℝ 2 D x := ((smooth_approximationDenominator m).of_le le_top).contDiffAt
  have hDx : 1 ≤ D x := approximationDenominator_ge_one hmEven hx
  have hvs : ContDiffAt ℝ 2 v x := contDiffAt_const.div hD (zero_lt_one.trans_le hDx).ne'
  have hv (l : ℕ) (hl : l ≤ 2) : ‖iteratedFDeriv ℝ l v x‖ ≤ 4*M^2 :=
    norm_jet_inv_at hD hDx hM (fun l _ hl => jet_approximationDenominator m hx hl) hl
  have hnum (l : ℕ) (hl : l ≤ 2) : ‖iteratedFDeriv ℝ l (d.numeratorError m) x‖ ≤ C := by
    apply (le_div_iff₀ (pow_pos hm₀ _)).mpr
    rw [mul_comm]
    exact (he x hx l hl).le
  have hb := norm_jet_mul_at (numeratorError_smooth d m (unitBoundary_ne_zero hx)) hvs
    hCn (by positivity : 0 ≤ 4*M^2) hnum hv hk
  have hne := unitBoundary_ne_zero hx
  have heq : (fun y => g y-approximation d.U d.V m y) =ᶠ[𝓝 x]
      fun y => d.numeratorError m y*v y := by
    filter_upwards [continuousAt_id.eventually_ne hne] with y hy
    have hy' := (approximationDenominator_pos hmEven (show y ≠ 0 from hy)).ne'
    dsimp [RationalChartData.numeratorError,approximation,v,D]
    field_simp [hy']
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hM' : M ≤ 12*(m:ℝ)^2 := by
    have hh : (m:ℝ)+1 ≤ 2*(m:ℝ) := by linarith
    calc
      _ ≤ 3*(2*(m:ℝ))^2 := by dsimp [M]; gcongr
      _ = _ := by ring
  calc
    _ ≤ (m:ℝ)^p*(4*C*(4*M^2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (m:ℝ)^p*(4*C*(4*(12*(m:ℝ)^2)^2)) := by gcongr
    _ = ε/2 := by
      dsimp [C,δ]
      rw [pow_add]
      field_simp [hm₀.ne']
      ring
    _ < _ := half_lt_self hε

theorem referenceApproximation_uniform_c2 (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ unitBoundary, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k (fun y => transportedScore y-referenceApproximation m y) x‖ < ε :=
  fermatApproximation_uniform_c2 referenceChartData p hε

theorem interpolationApproximation_uniform_c2 (i : Fin 3) (j : Fin 2) (p : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ x ∈ unitBoundary, ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k
        (fun y => interpolation i (tangent i j) y-interpolationApproximation i j m y) x‖ < ε :=
  fermatApproximation_uniform_c2 (interpolationChartData i j) p hε

#print axioms termError_uniform
#print axioms fermatApproximation_uniform_c2
#print axioms referenceApproximation_uniform_c2
#print axioms interpolationApproximation_uniform_c2

end Qi.RealConstruction
