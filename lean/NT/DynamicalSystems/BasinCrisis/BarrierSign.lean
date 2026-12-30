import NT.DynamicalSystems.BasinCrisis.Barrier

namespace BasinCrisis

open Set

/-- A double zero and a uniform second-derivative lower bound give the
quadratic growth needed at both sides of a moving barrier's contact. -/
theorem barrier_residual_quadratic {R D E : ℝ → ℝ} {a κ : ℝ}
    (ha : 0 ≤ a) (hzero : R 0 = 0) (hflat : D 0 = 0)
    (hR : ∀ x ∈ Icc (-a) a, HasDerivAt R (D x) x)
    (hD : ∀ x ∈ Icc (-a) a, HasDerivAt D (E x) x)
    (hE : ∀ x ∈ Icc (-a) a, κ ≤ E x) :
    ∀ x ∈ Icc (-a) a, κ / 2 * x ^ 2 ≤ R x := by
  let P : ℝ → ℝ := fun x => R x - κ / 2 * x ^ 2
  let Q : ℝ → ℝ := fun x => D x - κ * x
  have hP x (hx : x ∈ Icc (-a) a) : HasDerivAt P (Q x) x := by
    convert (hR x hx).sub (((hasDerivAt_id x).pow 2).const_mul (κ / 2)) using 1
    simp [Q]
    ring
  have hQ x (hx : x ∈ Icc (-a) a) : HasDerivAt Q (E x - κ) x := by
    simpa [Q] using (hD x hx).sub ((hasDerivAt_id x).const_mul κ)
  have hP₀ : P 0 = 0 := by simp [P, hzero]
  have hQ₀ : Q 0 = 0 := by simp [Q, hflat]
  have h₀ : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha⟩
  have hQm : MonotoneOn Q (Icc (-a) a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hQ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hQ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hQ x (interior_subset hx)).deriv]; exact sub_nonneg.mpr (hE _ (interior_subset hx)))
  have hright : Icc (0 : ℝ) a ⊆ Icc (-a) a := fun _ hx => ⟨h₀.1.trans hx.1, hx.2⟩
  have hleft : Icc (-a) 0 ⊆ Icc (-a) a := fun _ hx => ⟨hx.1, hx.2.trans ha⟩
  have hr : MonotoneOn P (Icc 0 a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hP x (hright hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hP x (hright (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hP x (hright hx')).deriv, ← hQ₀]
        exact hQm h₀ (hright hx') hx'.1)
  have hl : AntitoneOn P (Icc (-a) 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hP x (hleft hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hP x (hleft (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hP x (hleft hx')).deriv, ← hQ₀]
        exact hQm (hleft hx') h₀ hx'.2)
  intro x hx
  apply sub_nonneg.mp
  change 0 ≤ P x
  rw [← hP₀]
  rcases le_total 0 x with h | h
  · exact hr ⟨le_rfl, ha⟩ ⟨h, hx.2⟩ h
  · exact hl ⟨hx.1, h⟩ ⟨h₀.1, le_rfl⟩ h

/-- The local quadratic estimate and an off-tube reference margin give a
global lower bound. This applies phase by phase with uniform constants. -/
theorem barrier_residual_global {Θ : Type*} {R Rref : ℝ → Θ → ℝ} {a A κ m : ℝ}
    (hA : 0 < A) (hκ : 0 < κ) (hm : 0 < m)
    (hlocal : ∀ x θ, |x| ≤ a → κ / 2 * x ^ 2 ≤ R x θ)
    (hfar : ∀ x θ, a < |x| → |x| ≤ A → m ≤ Rref x θ)
    (hclose : ∀ x θ, a < |x| → |x| ≤ A → |R x θ - Rref x θ| ≤ m / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x θ, |x| ≤ A → c * x ^ 2 ≤ R x θ := by
  let c := min (κ / 2) (m / (2 * A ^ 2))
  have hA₂ : 0 < A ^ 2 := pow_pos hA 2
  refine ⟨c, lt_min (by positivity) (div_pos hm (by positivity)), ?_⟩
  intro x θ hx
  by_cases h : |x| ≤ a
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg x)).trans (hlocal x θ h)
  · have h' := lt_of_not_ge h
    have hx₂ : x ^ 2 ≤ A ^ 2 := by
      have he : |x| ^ 2 = x ^ 2 := sq_abs _
      rw [← he]
      gcongr
    calc
      c * x ^ 2 ≤ (m / (2 * A ^ 2)) * x ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (m / (2 * A ^ 2)) * A ^ 2 := mul_le_mul_of_nonneg_left hx₂ (by positivity)
      _ = m / 2 := by field_simp [ne_of_gt hA₂]
      _ ≤ R x θ := by
        have hd := neg_abs_le (R x θ - Rref x θ)
        linarith [hfar x θ h' hx, hclose x θ h' hx]

/-- Positivity of the derivative of the *shifted output height*, together
with the lower residual and a strict top margin, gives trapping and the
exact zero-edge preimage in normalized coordinates. -/
theorem shifted_barrier_band {Θ : Type*} {G : ℝ → Θ → ℝ → ℝ}
    {A H c : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hbottom : ∀ x θ, |x| ≤ A → c * x ^ 2 ≤ G x θ 0)
    (hzero : ∀ θ, G 0 θ 0 = 0)
    (htop : ∀ x θ, |x| ≤ A → G x θ H < H)
    (hG : ∀ x θ w, |x| ≤ A → w ∈ Icc 0 H → DifferentiableAt ℝ (G x θ) w)
    (hslope : ∀ x θ w, |x| ≤ A → w ∈ Ioo 0 H → 0 < deriv (G x θ) w) :
    ∀ x θ w, |x| ≤ A → w ∈ Icc 0 H →
      G x θ w ∈ Ico 0 H ∧ (G x θ w = 0 ↔ x = 0 ∧ w = 0) := by
  intro x θ w hx hw
  have hmono : StrictMonoOn (G x θ) (Icc 0 H) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hG x θ t hx ht).continuousAt.continuousWithinAt)
      (fun t ht => hslope x θ t hx (by simpa only [interior_Icc] using ht))
  have hb := hbottom x θ hx
  have hbase : 0 ≤ G x θ 0 := (mul_nonneg hc.le (sq_nonneg _)).trans hb
  have hzmem : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH.le⟩
  have hHmem : H ∈ Icc 0 H := ⟨hH.le, le_rfl⟩
  have hwbot := hmono.monotoneOn hzmem hw hw.1
  refine ⟨⟨hbase.trans hwbot,
    (hmono.monotoneOn hw hHmem hw.2).trans_lt (htop x θ hx)⟩, ?_⟩
  constructor
  · intro he
    have hwzero : w = 0 := by
      by_contra hne
      exact (hbase.trans_lt (hmono hzmem hw (lt_of_le_of_ne hw.1 (Ne.symm hne)))).ne' he
    have hxzero : x = 0 := by
      by_contra hne
      have hpos := (mul_pos hc (sq_pos_of_ne_zero hne)).trans_le hb
      exact hpos.ne' (hwzero ▸ he)
    exact ⟨hxzero, hwzero⟩
  · rintro ⟨rfl,rfl⟩
    exact hzero θ

#print axioms barrier_residual_quadratic
#print axioms barrier_residual_global
#print axioms shifted_barrier_band

end BasinCrisis
