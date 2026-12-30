import NT.DynamicalSystems.BasinCrisis.SlowProjectiveLinearization

namespace BasinCrisis

noncomputable section

def slowGraphRemainder {s : ℝ} (α : ℝ) (N M : NormalBlock (StripFunction s))
    (P Q : StripFunction s) : StripFunction s :=
  let H := M.delta N
  let W := Q - P
  H.a * stripShift α W - H.lam * W + N.c * stripShift α W * W +
    H.c * (stripShift α Q * W + stripShift α W * P)

private theorem slow_quadratic_equation {s α L : ℝ} {N M : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q)
    (heV : SlowLinearEquation α N (M.delta N) P V) (z : fourierStrip s) :
    let Z := Q - P - V
    slowBaseLambda α N P z * Z z - slowBaseN N P z * Z (stripTranslation s α z) =
      slowGraphRemainder α N M P Q z := by
  have hp := (slow_graph_triangularization hL hN hP heP z).1
  have hq := (slow_graph_triangularization hL hM hQ heQ z).1
  have hv := heV z
  simp only [slowBaseLambda, slowBaseN, slowLinearForcing, NormalBlock.delta, stripShift_apply,
    BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.sub_apply] at hv
  simp only [slowBaseLambda, slowBaseN, slowGraphRemainder, NormalBlock.delta, stripShift_apply,
    BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.sub_apply]
  linear_combination hq - hp - hv

private theorem slow_graph_remainder_norm {s α L d : ℝ} {N M : NormalBlock (StripFunction s)}
    (hN : NearStripNormal s N L) (hH : NormalBlockBound (M.delta N) d)
    {P Q : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4) (hW : ‖Q - P‖ ≤ 2*d) :
    ‖slowGraphRemainder α N M P Q‖ ≤ (11/2)*d^2 := by
  let H := M.delta N
  let W := Q-P
  let O := stripShift α W
  let U := stripShift α Q
  have ho := (stripShift_norm_le α W).trans hW
  have hu := (stripShift_norm_le α Q).trans hQ
  have hc : ‖N.c‖ ≤ 1/8 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun z => (hN z).c
  have hmul (f g : StripFunction s) {x y : ℝ} (hx : ‖f‖ ≤ x) (hy : ‖g‖ ≤ y) :
      ‖f * g‖ ≤ x * y :=
    (norm_mul_le f g).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h1 := hmul H.a O hH.a ho
  have h2 := hmul H.lam W hH.lam hW
  have h3 := hmul (N.c * O) W (hmul N.c O hc ho) hW
  have h4 := hmul H.c (U * W + O * P) hH.c
    ((norm_add_le _ _).trans (add_le_add (hmul U W hu hW) (hmul O P ho hP)))
  change ‖H.a * O - H.lam * W + N.c * O * W + H.c * (U * W + O * P)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4 |>.trans_eq ?_)
  ring

/-- Taylor estimate on the original strip. The error after the linear
normal-block correction is quadratic in the uniform block change. -/
theorem slow_graph_quadratic_remainder {s α L d : ℝ} {N M : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    (hd : 0 ≤ d) (hδ : NormalBlockBound (M.delta N) d)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q)
    (heV : SlowLinearEquation α N (M.delta N) P V) :
    ‖Q - P - V‖ ≤ 5*d^2 := by
  let Z := Q - P - V
  let R := slowGraphRemainder α N M P Q
  have hW : ‖Q-P‖ ≤ 2*d := by
    rw [norm_sub_rev]
    exact slow_graph_block_stability hL hN hM hd (by simpa only [NormalBlock.delta, norm_sub_rev] using hδ.lam)
      (by simpa only [NormalBlock.delta, norm_sub_rev] using hδ.b)
      (by simpa only [NormalBlock.delta, norm_sub_rev] using hδ.c)
      (by simpa only [NormalBlock.delta, norm_sub_rev] using hδ.a) hP hQ heP heQ
  have hR := slow_graph_remainder_norm (α := α) hN hδ hP hQ hW
  have hsup : ‖Z‖ ≤ (1/2)*‖Z‖ + (11/5)*d^2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    let w := stripTranslation s α z
    let D := slowBaseLambda α N P z
    let n := slowBaseN N P z
    have he : D * Z z = n * Z w + R z := by
      have h := slow_quadratic_equation hL hN hM hP hQ heP heQ heV z
      change D * Z z - n * Z w = R z at h
      linear_combination h
    have hb := slow_graph_triangularization hL hN hP heP z
    have hD : (5/2 : ℝ) ≤ ‖D‖ := hb.2.2
    have hn : ‖n‖ ≤ 37/32 := by
      have hh := norm_sub_norm_le n (1 : ℂ)
      rw [norm_one] at hh
      have hn₀ : ‖n-1‖ ≤ 5/32 := hb.2.1
      linarith
    have hzm := Z.norm_coe_le_norm w
    have hrm := (R.norm_coe_le_norm z).trans hR
    have hm : (5/2)*‖Z z‖ ≤ (37/32)*‖Z‖ + (11/2)*d^2 := by
      calc
        _ ≤ ‖D * Z z‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
        _ ≤ _ := by
          rw [he]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          exact add_le_add (mul_le_mul hn hzm (norm_nonneg _) (by norm_num)) hrm
    linarith [norm_nonneg Z]
  change ‖Z‖ ≤ _
  linarith [sq_nonneg d]

#print axioms slow_graph_quadratic_remainder

end
end BasinCrisis
