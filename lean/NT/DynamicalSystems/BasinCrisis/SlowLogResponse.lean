import NT.DynamicalSystems.BasinCrisis.SlowProjectiveRemainder

namespace BasinCrisis

open Set

noncomputable section

theorem positive_re_of_near_one {n : ℂ} (hn : ‖n - 1‖ < 1) : 0 < n.re := by
  have h := (neg_le_abs (n-1).re).trans ((Complex.abs_re_le_norm (n - 1)).trans hn.le)
  have hh := (Complex.abs_re_le_norm (n - 1)).trans_lt hn
  rw [Complex.sub_re, Complex.one_re] at hh
  exact (abs_lt.mp hh).1 |> fun h' => by linarith

theorem slow_multiplier_lower {n : ℂ} (hn : ‖n-1‖ ≤ 5/32) : (27/32 : ℝ) ≤ ‖n‖ := by
  have hh := norm_sub_norm_le (1 : ℂ) n
  rw [norm_one, norm_sub_rev] at hh
  linarith

theorem slow_multiplier_nonzero {n : ℂ} (hn : ‖n-1‖ ≤ 5/32) : n ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 27/32).trans_le (slow_multiplier_lower hn))

/-- Taylor's logarithm estimate with a moving base multiplier, keeping
the principal branch on the actual two nearby values. -/
theorem near_one_log_quadratic {n m : ℂ} (hn : ‖n-1‖ ≤ 5/32) (hm : ‖m-1‖ ≤ 5/32) :
    ‖Complex.log m - Complex.log n - (m-n)/n‖ ≤ 2 * ‖m-n‖^2 := by
  let w := (m - n) / n
  have hn₀ : n ≠ 0 := slow_multiplier_nonzero hn
  have hr := slow_multiplier_lower hn
  have hd : ‖m-n‖ ≤ 5/16 := by
    have he : m-n = (m-1) - (n-1) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  have hw' : ‖w‖ ≤ ‖m-n‖ / (27/32 : ℝ) := by
    rw [show ‖w‖ = ‖m-n‖ / ‖n‖ by exact norm_div _ _]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hr
  have hw : ‖w‖ ≤ 1/2 := by
    apply hw'.trans
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 27/32)).2
    linarith
  have hnre := positive_re_of_near_one (hn.trans_lt (by norm_num))
  have hwr : 0 < (1+w).re :=
    positive_re_of_near_one (by rw [add_sub_cancel_left]; linarith)
  have hwne : 1+w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hwr
    exact (lt_irrefl _ hwr)
  have harg₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hnre))
  have harg₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hwr))
  have hlog := Complex.log_mul hn₀ hwne (show Complex.arg n + Complex.arg (1+w) ∈ Ioc (-Real.pi) Real.pi from
    ⟨by linarith [harg₁.1, harg₂.1], by linarith [harg₁.2, harg₂.2]⟩)
  have he : n * (1+w) = m := by
    dsimp [w]
    field_simp
    ring
  rw [he] at hlog
  change ‖Complex.log m - Complex.log n - w‖ ≤ _
  rw [hlog, add_sub_cancel_left]
  have hw2 : ‖w‖ ^ 2 ≤ (‖m - n‖ / (27/32 : ℝ)) ^ 2 := by gcongr
  have h_inv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    have hgap : (1/2 : ℝ) ≤ 1 - ‖w‖ := by linarith
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) hgap).trans_eq (by norm_num)
  calc
    _ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := Complex.norm_log_one_add_sub_self_le (by linarith)
    _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖w‖ ^ 2 := by ring
    _ ≤ (‖m-n‖ / (27/32 : ℝ)) ^ 2 := hw2
    _ ≤ _ := by nlinarith [sq_nonneg ‖m-n‖]

/-- The actual linear variation of the slow multiplier `n=a+cP`. -/
def slowMultiplierLinearVariation {s : ℝ} (N H : NormalBlock (StripFunction s))
    (P V : StripFunction s) : StripFunction s :=
  H.a + H.c * P + N.c * V

private theorem bounded_mul_le {s : ℝ} {f g : StripFunction s} {a b : ℝ}
    (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) : ‖f*g‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))

/-- The finite difference and the first-order remainder of the actual
slow multiplier, with no strip loss. The graph variation is (only)
used through its verified linear equation. -/
theorem slow_multiplier_variation_bounds {s α L d : ℝ} {N M : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    (hd : 0 ≤ d) (hΔ : NormalBlockBound (M.delta N) d)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q)
    (heV : SlowLinearEquation α N (M.delta N) P V) :
    ‖slowBaseN M Q - slowBaseN N P‖ ≤ (3/2)*d ∧
    ‖slowBaseN M Q - slowBaseN N P - slowMultiplierLinearVariation N (M.delta N) P V‖ ≤ (21/8)*d^2 := by
  let H := M.delta N
  let W := Q - P
  have hc : ‖N.c‖ ≤ 1/8 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun z => (hN z).c
  have hW : ‖W‖ ≤ 2*d := by
    have hf := slow_graph_block_stability hL hM hN hd hΔ.lam hΔ.b hΔ.c hΔ.a hQ hP heQ heP
    exact hf
  have hZ : ‖W-V‖ ≤ 5*d^2 := slow_graph_quadratic_remainder hL hN hM hd hΔ hP hQ heP heQ heV
  have he : slowBaseN M Q - slowBaseN N P = H.a + H.c * Q + N.c * W := by
    dsimp only [slowBaseN, H, NormalBlock.delta, W]
    ring
  have hr : slowBaseN M Q - slowBaseN N P - slowMultiplierLinearVariation N H P V =
      H.c * W + N.c * (W-V) := by
    dsimp only [slowBaseN, slowMultiplierLinearVariation, H, NormalBlock.delta, W]
    ring
  constructor
  · rw [he]
    have h1 := bounded_mul_le hΔ.c hQ
    have h2 := bounded_mul_le hc hW
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hΔ.a h1)) h2).trans_eq ?_)
    ring
  · change ‖slowBaseN M Q - slowBaseN N P - slowMultiplierLinearVariation N H P V‖ ≤ _
    rw [hr]
    have h1 := bounded_mul_le hΔ.c hW
    have h2 := bounded_mul_le hc hZ
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Response of the logarithmic slow multiplier for the Newton scale
equation. In particular the (cV) term cannot be dropped. -/
theorem slow_log_response_quadratic {s α L d : ℝ} {N M : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    (hd : 0 ≤ d) (hΔ : NormalBlockBound (M.delta N) d)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q)
    (heV : SlowLinearEquation α N (M.delta N) P V) (z : fourierStrip s) :
    let n := slowBaseN N P z
    let m := slowBaseN M Q z
    let ν := slowMultiplierLinearVariation N (M.delta N) P V z
    ‖Complex.log m - Complex.log n - ν/n‖ ≤ 8*d^2 := by
  let n := slowBaseN N P z
  let m := slowBaseN M Q z
  let ν := slowMultiplierLinearVariation N (M.delta N) P V z
  have hn : ‖n-1‖ ≤ 5/32 := (slow_graph_triangularization hL hN hP heP z).2.1
  have hm : ‖m-1‖ ≤ 5/32 := (slow_graph_triangularization hL hM hQ heQ z).2.1
  obtain ⟨hf, hr⟩ := slow_multiplier_variation_bounds hL hN hM hd hΔ hP hQ heP heQ heV
  have hf' : ‖m-n‖ ≤ (3/2)*d := ((slowBaseN M Q - slowBaseN N P).norm_coe_le_norm z).trans hf
  have hr' : ‖m-n-ν‖ ≤ (21/8)*d^2 :=
    ((slowBaseN M Q - slowBaseN N P - slowMultiplierLinearVariation N (M.delta N) P V).norm_coe_le_norm z).trans hr
  have hid : Complex.log m - Complex.log n - ν/n =
      (Complex.log m - Complex.log n - (m-n)/n) + ((m-n-ν)/n) := by
    rw [← div_sub_div_same]
    ring
  have hsq : ‖m-n‖ ^ 2 ≤ ((3/2)*d)^2 := by gcongr
  change ‖Complex.log m - Complex.log n - ν/n‖ ≤ _
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have hlog := (near_one_log_quadratic hn hm).trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  rw [norm_div]
  have hb := (div_le_div_of_nonneg_left (norm_nonneg (m-n-ν))
    (by norm_num : (0 : ℝ) < 27/32) (slow_multiplier_lower hn)).trans
    (div_le_div_of_nonneg_right hr' (by norm_num : (0 : ℝ) ≤ 27/32))
  exact (add_le_add hlog hb).trans (by nlinarith [sq_nonneg d])

#print axioms slow_multiplier_lower
#print axioms near_one_log_quadratic
#print axioms slow_multiplier_variation_bounds
#print axioms slow_log_response_quadratic

end
end BasinCrisis
