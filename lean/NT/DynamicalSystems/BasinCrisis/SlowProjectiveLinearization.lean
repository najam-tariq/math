import NT.DynamicalSystems.BasinCrisis.SlowProjectiveLine
import NT.DynamicalSystems.BasinCrisis.AnalyticStripAffine

namespace BasinCrisis

open scoped NNReal

noncomputable section

def NormalBlock.delta {E : Type*} [Sub E] (M N : NormalBlock E) : NormalBlock E :=
  ⟨M.lam - N.lam, M.b - N.b, M.c - N.c, M.a - N.a⟩

structure NormalBlockBound {E : Type*} [Norm E] (H : NormalBlock E) (d : ℝ) : Prop where
  lam : ‖H.lam‖ ≤ d
  b : ‖H.b‖ ≤ d
  c : ‖H.c‖ ≤ d
  a : ‖H.a‖ ≤ d

def stripShift {s : ℝ} (α : ℝ) (P : StripFunction s) : StripFunction s :=
  P.compContinuous (stripTranslation s α)

@[simp] theorem stripShift_apply {s : ℝ} (α : ℝ) (P : StripFunction s) (z : fourierStrip s) :
    stripShift α P z = P (stripTranslation s α z) := rfl

theorem stripShift_norm_le {s : ℝ} (α : ℝ) (P : StripFunction s) :
    ‖stripShift α P‖ ≤ ‖P‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun z => P.norm_coe_le_norm (stripTranslation s α z)

def slowBaseLambda {s : ℝ} (α : ℝ) (N : NormalBlock (StripFunction s)) (P : StripFunction s) :
    StripFunction s := N.lam - N.c * stripShift α P

def slowBaseN {s : ℝ} (N : NormalBlock (StripFunction s)) (P : StripFunction s) :
    StripFunction s := N.a + N.c * P

/-- The forcing term in the derivative of the cross-multiplied
projective graph equation with respect to all four block entries. -/
def slowLinearForcing {s : ℝ} (α : ℝ) (H : NormalBlock (StripFunction s)) (P : StripFunction s) :
    StripFunction s := H.a * stripShift α P - H.b - H.lam * P + H.c * stripShift α P * P

def SlowLinearEquation {s : ℝ} (α : ℝ) (N H : NormalBlock (StripFunction s))
    (P V : StripFunction s) : Prop :=
  ∀ z, slowBaseLambda α N P z * V z - slowBaseN N P z * V (stripTranslation s α z) =
    slowLinearForcing α H P z

theorem norm_slowLinearForcing {s α d : ℝ} {H : NormalBlock (StripFunction s)}
    (hH : NormalBlockBound H d) {P : StripFunction s} (hP : ‖P‖ ≤ 1/4) :
    ‖slowLinearForcing α H P‖ ≤ (25/16) * d := by
  let p := stripShift α P
  have hp : ‖p‖ ≤ 1/4 := (stripShift_norm_le α P).trans hP
  have hmul (f g : StripFunction s) {x y : ℝ} (hx : ‖f‖ ≤ x) (hy : ‖g‖ ≤ y) :
      ‖f * g‖ ≤ x * y :=
    (norm_mul_le f g).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h1 := hmul H.a p hH.a hp
  have h2 := hmul H.lam P hH.lam hP
  have h3 := hmul (H.c * p) P (hmul H.c p hH.c hp) hP
  change ‖H.a * p - H.b - H.lam * P + H.c * p * P‖ ≤ _
  exact (norm_add_le _ _).trans (((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 hH.b)) h2)) h3)).trans_eq (by ring))

/-- Solve the derivative equation of the slow projective graph on the
original strip, with the inhomogeneity from all four normal entries.
The coefficients are the actual current multiplier and shifted fast
quotient, not their diagonal reference values. -/
theorem holomorphic_slow_linearization {s α L d : ℝ} {N H : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hNh : HolomorphicStripNormal N)
    (hH : NormalBlockBound H d) (hHh : HolomorphicStripNormal H)
    {P : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hPh : StripHolomorphic P)
    (he : SlowGraphEquation α N P) :
    ∃! V : StripFunction s, SlowLinearEquation α N H P V ∧
      StripHolomorphic V ∧ ‖V‖ ≤ (5/4) * d := by
  let D := slowBaseLambda α N P
  let n := slowBaseN N P
  let f := slowLinearForcing α H P
  have hlo (z : fourierStrip s) : (5/2 : ℝ) ≤ ‖D z‖ :=
    (slow_graph_triangularization hL hN hP he z).2.2
  have hD : StripHolomorphic D := stripHolomorphic_sub hNh.lam
    (stripHolomorphic_mul hNh.c (stripHolomorphic_comp_shift hPh))
  have hn : StripHolomorphic n := stripHolomorphic_add hNh.a (stripHolomorphic_mul hNh.c hPh)
  have hf : StripHolomorphic f := by
    have hp := stripHolomorphic_comp_shift (α := α) hPh
    exact stripHolomorphic_add
      (stripHolomorphic_sub (stripHolomorphic_sub (stripHolomorphic_mul hHh.a hp) hHh.b)
        (stripHolomorphic_mul hHh.lam hPh))
      (stripHolomorphic_mul (stripHolomorphic_mul hHh.c hp) hPh)
  have hnNorm : ‖n‖ ≤ 37/32 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    have hh := norm_sub_norm_le (n z) (1 : ℂ)
    rw [norm_one] at hh
    have hn₀ : ‖n z - 1‖ ≤ 5/32 := (slow_graph_triangularization hL hN hP he z).2.1
    linarith
  let invD := stripReciprocal D (by norm_num : (0 : ℝ) < 5/2) hlo
  have hi : StripHolomorphic invD := stripReciprocal_holomorphic (by norm_num) hlo hD
  have hin : ‖invD‖ ≤ (2/5 : ℝ) := by
    simpa [invD] using stripReciprocal_norm_le D (by norm_num : (0 : ℝ) < 5/2) hlo
  have hco : ‖invD * n‖ ≤ (1/2 : ℝ≥0) := by
    apply (norm_mul_le _ _).trans
    exact (mul_le_mul hin hnNorm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hfor : ‖invD * f‖ ≤ (5/8) * d := by
    apply (norm_mul_le _ _).trans
    calc
      _ ≤ (2/5) * ((25/16) * d) := mul_le_mul hin (norm_slowLinearForcing hH hP)
        (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  obtain ⟨V, hV, huniq⟩ := holomorphic_strip_affine_solve α (invD * n) (invD * f)
    (q := 1/2) (by norm_num) hco (stripHolomorphic_mul hi hn) (stripHolomorphic_mul hi hf)
  have hne (z : fourierStrip s) : D z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 5/2).trans_le (hlo z))
  have hequiv (V : StripFunction s) :
      SlowLinearEquation α N H P V ↔
        ∀ z, V z = (invD * n) z * V (stripTranslation s α z) + (invD * f) z := by
    constructor
    · intro h z
      have hv := congrArg (fun w : ℂ => (D z)⁻¹ * w) (h z)
      change (D z)⁻¹ * (D z * V z - n z * V (stripTranslation s α z)) = (D z)⁻¹ * f z at hv
      simp only [mul_sub, ← mul_assoc, inv_mul_cancel₀ (hne z), one_mul] at hv
      simpa only [BoundedContinuousFunction.mul_apply, invD, stripReciprocal_apply] using
        eq_add_of_sub_eq' hv
    · intro h z
      have hv := congrArg (fun w : ℂ => D z * w) (h z)
      simp only [invD, BoundedContinuousFunction.mul_apply, stripReciprocal_apply, mul_add,
        ← mul_assoc, mul_inv_cancel₀ (hne z), one_mul] at hv
      change D z * V z - n z * V (stripTranslation s α z) = f z
      linear_combination hv
  have hsup (W : StripFunction s)
      (hW : ∀ z, W z = (invD * n) z * W (stripTranslation s α z) + (invD * f) z) :
      ‖W‖ ≤ ‖invD * f‖ / (1 - ((1/2 : ℝ≥0) : ℝ)) := by
    have hnZ : ‖W‖ ≤ ((1/2 : ℝ≥0) : ℝ) * ‖W‖ + ‖invD * f‖ := by
      apply (BoundedContinuousFunction.norm_le (by positivity)).2
      intro z
      rw [hW z]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (mul_le_mul (((invD*n).norm_coe_le_norm z).trans hco)
         (W.norm_coe_le_norm _) (norm_nonneg _) (by positivity)) ((invD*f).norm_coe_le_norm z)
    apply (le_div_iff₀ (by norm_num)).2
    nlinarith
  have hvb : ‖V‖ ≤ (5/4) * d := by
    apply hV.2.2.trans
    exact (div_le_div_of_nonneg_right hfor (by norm_num)).trans_eq (by
      norm_num
      ring)
  refine ⟨V, ⟨(hequiv V).2 hV.1, hV.2.1, hvb⟩, ?_⟩
  intro X hx
  have h := (hequiv X).1 hx.1
  exact huniq X ⟨h, hx.2.1, hsup X h⟩

#print axioms norm_slowLinearForcing
#print axioms holomorphic_slow_linearization

end
end BasinCrisis
