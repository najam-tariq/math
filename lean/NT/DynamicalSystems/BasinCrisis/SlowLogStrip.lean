import NT.DynamicalSystems.BasinCrisis.SlowLogResponse

namespace BasinCrisis

open Set

noncomputable section

private theorem near_one_log_norm {n : ℂ} (hn : ‖n-1‖ ≤ 5/32) :
    ‖Complex.log n‖ ≤ 1/4 := by
  have ht := near_one_log_quadratic (n := 1) (m := n) (by norm_num) hn
  rw [Complex.log_one, sub_zero, div_one] at ht
  have hw : ‖n - 1‖ ^ 2 ≤ (5/32 : ℝ)^2 := by gcongr
  have hh := norm_sub_norm_le (Complex.log n) (n-1)
  linarith

/-- The scale equation uses the principal logarithm as a bounded
holomorphic observable on the same strip as the slow multiplier. -/
def stripSlowLog {s : ℝ} (n : StripFunction s) (h : ∀ z, ‖n z - 1‖ ≤ 5/32) :
    StripFunction s := by
  have hc : Continuous (fun z => Complex.log (n z)) := by
    apply continuous_iff_continuousAt.2
    intro z
    have hr := positive_re_of_near_one ((h z).trans_lt (by norm_num))
    exact (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2 (Or.inl hr))).continuousAt.comp
      n.continuous.continuousAt
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun z => Complex.log (n z)) hc (1/4)
    (fun z => near_one_log_norm (h z))

@[simp] theorem stripSlowLog_apply {s : ℝ} (n : StripFunction s) (h : ∀ z, ‖n z - 1‖ ≤ 5/32)
    (z : fourierStrip s) : stripSlowLog n h z = Complex.log (n z) := rfl

theorem stripSlowLog_holomorphic {s : ℝ} {n : StripFunction s} (hn : StripHolomorphic n)
    (h : ∀ z, ‖n z - 1‖ ≤ 5/32) : StripHolomorphic (stripSlowLog n h) := by
  have hlog : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun _ hz =>
    (Complex.differentiableAt_log hz).differentiableWithinAt
  have hmaps : MapsTo (stripExtend n) (fourierStrip s) Complex.slitPlane := by
    intro z hz
    rw [stripExtend_apply _ hz]
    exact Complex.mem_slitPlane_iff.2 (Or.inl (positive_re_of_near_one ((h _).trans_lt (by norm_num))))
  apply (hlog.comp hn hmaps).congr
  intro z hz
  simp only [Function.comp_apply, stripExtend_apply _ hz, stripSlowLog_apply]

theorem stripSlowLog_periodic {s : ℝ} {n : StripFunction s} (hn : StripPeriodic n)
    (h : ∀ z, ‖n z - 1‖ ≤ 5/32) : StripPeriodic (stripSlowLog n h) := by
  intro z
  simp only [stripSlowLog_apply, hn z]

def stripSlowLogVariation {s : ℝ} (n δn : StripFunction s)
    (h : ∀ z, ‖n z - 1‖ ≤ 5/32) : StripFunction s :=
  stripReciprocal n (by norm_num : (0 : ℝ) < 27/32)
    (fun z => slow_multiplier_lower (h z)) * δn

theorem stripSlowLogVariation_apply {s : ℝ} (n δn : StripFunction s)
    (h : ∀ z, ‖n z - 1‖ ≤ 5/32) (z : fourierStrip s) :
    stripSlowLogVariation n δn h z = δn z / n z := by
  simp only [stripSlowLogVariation, BoundedContinuousFunction.mul_apply,
    stripReciprocal_apply, div_eq_mul_inv, mul_comm]

theorem stripSlowLogVariation_holomorphic {s : ℝ} {n δn : StripFunction s}
    (hn : StripHolomorphic n) (hd : StripHolomorphic δn)
    (h : ∀ z, ‖n z - 1‖ ≤ 5/32) : StripHolomorphic (stripSlowLogVariation n δn h) :=
  stripHolomorphic_mul (stripReciprocal_holomorphic (by norm_num) (fun z => slow_multiplier_lower (h z)) hn) hd

theorem stripSlowLogVariation_periodic {s : ℝ} {n δn : StripFunction s}
    (hn : StripPeriodic n) (hd : StripPeriodic δn)
    (h : ∀ z, ‖n z - 1‖ ≤ 5/32) : StripPeriodic (stripSlowLogVariation n δn h) := by
  intro z
  simp only [stripSlowLogVariation_apply, hn z, hd z]

/-- Supremum Taylor bound for the actual logarithmic scale response,
in the same Banach strip norm used by the Newton solver. -/
theorem slow_log_strip_remainder {s α L d : ℝ} {N M : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    (hd : 0 ≤ d) (hΔ : NormalBlockBound (M.delta N) d)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q)
    (heV : SlowLinearEquation α N (M.delta N) P V) :
    let n := slowBaseN N P
    let m := slowBaseN M Q
    let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hN hP heP z).2.1
    let hm : ∀ z, ‖m z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hM hQ heQ z).2.1
    let ν := slowMultiplierLinearVariation N (M.delta N) P V
    ‖stripSlowLog m hm - stripSlowLog n hn - stripSlowLogVariation n ν hn‖ ≤ 8*d^2 := by
  dsimp only
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sub_apply,
    stripSlowLog_apply, stripSlowLog_apply, stripSlowLogVariation_apply]
  exact slow_log_response_quadratic hL hN hM hd hΔ hP hQ heP heQ heV z

#print axioms stripSlowLog_holomorphic
#print axioms stripSlowLog_periodic
#print axioms stripSlowLogVariation_holomorphic
#print axioms slow_log_strip_remainder

end
end BasinCrisis
