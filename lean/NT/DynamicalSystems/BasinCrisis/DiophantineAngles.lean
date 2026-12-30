import Mathlib

namespace BasinCrisis

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- The real lifts with a single divisor constant at all positive frequencies. -/
def diophantineAngles (γ τ : ℝ) : Set ℝ :=
  { α | ∀ k : ℕ, 0 < k → ∀ j : ℤ, γ / (k : ℝ) ^ τ ≤ |(k : ℝ) * α - (j : ℝ)| }

theorem isClosed_diophantineAngles (γ τ : ℝ) : IsClosed (diophantineAngles γ τ) := by
  have he : diophantineAngles γ τ =
      ⋂ (k : ℕ) (_ : 0 < k) (j : ℤ), {α : ℝ | γ / (k : ℝ) ^ τ ≤ |(k : ℝ) * α - (j : ℝ)|} := by
    ext α
    simp [diophantineAngles]
  rw [he]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun j => ?_
  exact isClosed_le continuous_const (((continuous_const.mul continuous_id).sub continuous_const).abs)

private def resonantCenters (N k : ℕ) : Finset ℤ :=
  Finset.Icc (-((N : ℤ) * k + 1)) ((N : ℤ) * k + 1)

private def resonantInterval (γ τ : ℝ) (k : ℕ) (j : ℤ) : Set ℝ :=
  Ioo ((j : ℝ) / k - (γ / (k : ℝ) ^ τ) / k) ((j : ℝ) / k + (γ / (k : ℝ) ^ τ) / k)

private def resonantCover (γ τ : ℝ) (N k : ℕ) : Set ℝ :=
  ⋃ j ∈ resonantCenters N k, resonantInterval γ τ k j

private theorem mem_resonantCover {γ τ α : ℝ} {N k : ℕ} {j : ℤ}
    (hγ : γ ≤ 1) (hτ : 0 ≤ τ) (hk : 0 < k) (hN : |α| ≤ N)
    (hbad : |(k : ℝ) * α - (j : ℝ)| < γ / (k : ℝ) ^ τ) :
    α ∈ resonantCover γ τ N k := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp := Real.one_le_rpow hk₁ hτ
  have hp₀ : 0 < (k : ℝ) ^ τ := zero_lt_one.trans_le hp
  have hγ₁ : γ / (k : ℝ) ^ τ ≤ 1 := (div_le_iff₀ hp₀).2 (by simpa using hγ.trans hp)
  have hj : |(j : ℝ)| ≤ (N : ℝ) * k + 1 := by
    have he : (j : ℝ) = (k : ℝ) * α - ((k : ℝ) * α - (j : ℝ)) := by ring
    calc
      |(j : ℝ)| ≤ |(k : ℝ) * α| + |(k : ℝ) * α - (j : ℝ)| := by
        calc
          |(j : ℝ)| = |(k : ℝ) * α - ((k : ℝ) * α - (j : ℝ))| := congrArg abs he
          _ ≤ _ := by
            rw [sub_eq_add_neg]
            simpa only [abs_neg] using abs_add_le ((k : ℝ) * α) (-((k : ℝ) * α - (j : ℝ)))
      _ ≤ (N : ℝ) * k + 1 := by
        rw [abs_mul, abs_of_pos hk₀, mul_comm (N : ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_left hN hk₀.le) (hbad.le.trans hγ₁)
  refine mem_iUnion.2 ⟨j, ?_⟩
  refine mem_iUnion.2 ⟨?_, ?_⟩
  · rw [resonantCenters, Finset.mem_Icc]
    have hh := abs_le.1 hj
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  · have hh := abs_lt.1 hbad
    change (j : ℝ) / k - (γ / (k : ℝ) ^ τ) / k < α ∧
      α < (j : ℝ) / k + (γ / (k : ℝ) ^ τ) / k
    rw [← sub_div, ← add_div, div_lt_iff₀ hk₀, lt_div_iff₀ hk₀]
    constructor <;> linarith

private theorem volume_resonantCover {γ τ : ℝ} (hγ : 0 ≤ γ) (N : ℕ)
    {k : ℕ} (hk : 0 < k) :
    volume (resonantCover γ τ N k) ≤ ENNReal.ofReal ((2 * γ * (2 * N + 3)) / (k : ℝ) ^ τ) := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let q := (γ / (k : ℝ) ^ τ) / (k : ℝ)
  have hq : 0 ≤ 2 * q := by dsimp [q]; positivity
  have hc : ((resonantCenters N k).card : ℝ) = 2 * (N : ℝ) * k + 3 := by
    have hz : ((resonantCenters N k).card : ℤ) = 2 * (N : ℤ) * k + 3 := by
      have hz₀ : 0 ≤ (N : ℤ) * (k : ℤ) := by positivity
      have hz₁ : -((N : ℤ) * k + 1) ≤ (N : ℤ) * k + 1 + 1 := by omega
      rw [resonantCenters, Int.card_Icc_of_le _ _ hz₁]
      ring
    exact_mod_cast hz
  calc
    _ ≤ ∑ j ∈ resonantCenters N k, volume (resonantInterval γ τ k j) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (((resonantCenters N k).card : ℝ) * (2 * q)) := by
      have he (j : ℤ) : volume (resonantInterval γ τ k j) = ENNReal.ofReal (2 * q) := by
        rw [resonantInterval, Real.volume_Ioo]
        congr 1
        dsimp [q]
        ring
      simp only [he, Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [hc]
      have hm : 2 * (N : ℝ) * k + 3 ≤ (2 * (N : ℝ) + 3) * k := by nlinarith
      calc
        _ ≤ (2 * (N : ℝ) + 3) * k * (2 * q) := mul_le_mul_of_nonneg_right hm hq
        _ = _ := by dsimp [q]; field_simp [hk₀.ne']

private theorem resonantUnion_volume_le {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 1 < τ) (N : ℕ) :
    volume (⋃ n : ℕ, resonantCover γ τ N (n + 1)) ≤
      ENNReal.ofReal (2 * γ * (2 * N + 3) *
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹) := by
  have hs : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hτ)
  let C : ℝ := 2 * γ * (2 * N + 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑' n : ℕ, volume (resonantCover γ τ N (n + 1)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹) := by
      apply ENNReal.tsum_le_tsum
      intro n
      simpa only [div_eq_mul_inv] using volume_resonantCover hγ N (Nat.succ_pos n)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (by positivity)) (hs.mul_left C)]
      rw [hs.tsum_mul_left]

/-- On every nondegenerate bounded interval and for every exponent
τ > 1, one uniform positive divisor constant works on a closed subset
of positive Lebesgue measure. -/
theorem diophantineAngles_positive_volume {a b τ : ℝ} (hab : a < b) (hτ : 1 < τ) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < volume (Icc a b ∩ diophantineAngles γ τ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b|)
  let S := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  let C : ℝ := 2 * (2 * N + 3) * S
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let γ := min 1 ((b - a) / (2 * (C + 1)))
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos (sub_pos.mpr hab) (by positivity))
  have hγC : γ * C < b - a := by
    have hbound := min_le_right (1 : ℝ) ((b - a) / (2 * (C + 1)))
    have hpos : 0 < 2 * (C + 1) := by positivity
    have hh := (le_div_iff₀ hpos).1 hbound
    nlinarith
  let U := ⋃ n : ℕ, resonantCover γ τ N (n + 1)
  have hU : volume U < volume (Icc a b) := by
    apply (resonantUnion_volume_le hγ.le hτ N).trans_lt
    rw [Real.volume_Icc]
    apply (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).2
    change 2 * γ * (2 * (N : ℝ) + 3) * S < b - a
    calc
      _ = γ * C := by dsimp [C]; ring
      _ < _ := hγC
  have hcover : Icc a b ⊆ (Icc a b ∩ diophantineAngles γ τ) ∪ U := by
    intro α hα
    by_cases hg : α ∈ diophantineAngles γ τ
    · exact Or.inl ⟨hα, hg⟩
    · right
      simp only [diophantineAngles, mem_setOf_eq, not_forall, not_le] at hg
      obtain ⟨k, hk, j, hj⟩ := hg
      have hαN : |α| ≤ (N : ℝ) := by
        apply abs_le.2
        exact ⟨(neg_le.mpr ((neg_le_abs a).trans ((le_max_left _ _).trans hN))).trans hα.1,
          hα.2.trans ((le_abs_self b).trans ((le_max_right _ _).trans hN))⟩
      refine mem_iUnion.2 ⟨k - 1, ?_⟩
      rw [Nat.sub_add_cancel hk]
      exact mem_resonantCover (min_le_left _ _) (zero_le_one.trans hτ.le) hk hαN hj
  refine ⟨γ, hγ, ?_⟩
  by_contra! h
  have hz : volume (Icc a b ∩ diophantineAngles γ τ) = 0 := le_antisymm h bot_le
  have hle : volume (Icc a b) ≤ volume (Icc a b ∩ diophantineAngles γ τ) + volume U :=
    (measure_mono hcover).trans (measure_union_le _ _)
  rw [hz, zero_add] at hle
  exact (not_le_of_gt hU) hle

/-- Uniform positive divisor constants exclude rational rotations. -/
theorem irrational_of_mem_diophantineAngles {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineAngles γ τ) : Irrational α := by
  rintro ⟨q, rfl⟩
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have he : (q.den : ℝ) * (q : ℝ) - (q.num : ℝ) = 0 := by
    rw [Rat.cast_def]
    field_simp [hden.ne']
    ring
  have hh := hα q.den q.den_pos q.num
  rw [he, abs_zero] at hh
  exact (not_le_of_gt (div_pos hγ (Real.rpow_pos_of_pos hden τ))) hh

/-- The actual circle Fourier divisor, using the nearest integer to the
frequency times the angle. -/
theorem diophantine_rotation_divisor {γ τ α : ℝ} (hα : α ∈ diophantineAngles γ τ)
    {k : ℕ} (hk : 0 < k) :
    4 * (γ / (k : ℝ) ^ τ) ≤ ‖Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ)) - 1‖ := by
  let x := (k : ℝ) * α
  let j := round x
  let t := x - (j : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hsmall : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have htrig := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg t)) hsmall
  have hcancel : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  rw [hcancel] at htrig
  have hphase :
      Complex.I * ((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) +
          (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [t, x, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
    ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [he, Real.abs_sin_eq_sin_abs_of_abs_le_pi, abs_mul, abs_of_pos Real.pi_pos]
  · have hnear : γ / (k : ℝ) ^ τ ≤ |t| := hα k hk j
    linarith
  · rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]

/-- The Fourier divisor for an arbitrary signed mode of a circle rotation. -/
def rotationDivisor (α : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ)) - 1

theorem diophantine_signed_divisor {γ τ α : ℝ} (hα : α ∈ diophantineAngles γ τ)
    {k : ℤ} (hk : k ≠ 0) :
    4 * (γ / (k.natAbs : ℝ) ^ τ) ≤ ‖rotationDivisor α k‖ := by
  have hn : ∀ x : ℝ, ‖Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1‖ =
      ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := by
    intro x
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one,
      show -x / 2 = -(x / 2) by ring, Real.sin_neg]
    simp [Real.norm_eq_abs]
  cases k with
  | ofNat n =>
    have h : 0 < n := Nat.pos_of_ne_zero fun hz => hk (by simp [hz])
    simpa [rotationDivisor] using diophantine_rotation_divisor hα h
  | negSucc n =>
    have h : (2 * Real.pi * (Int.negSucc n : ℝ) * α : ℝ) =
        -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α) := by simp [Int.cast_negSucc]; ring
    rw [rotationDivisor, h, hn]
    exact diophantine_rotation_divisor hα (Nat.succ_pos n)

/-- Mode-by-mode inversion of the scalar cohomological equation for
zero-mean Fourier data, with the loss explicit at every nonzero mode.
No convergence of an infinite Fourier series is assumed or asserted. -/
theorem zero_mean_rotation_mode_solve {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineAngles γ τ) (f : ℤ → ℂ) (hzero : f 0 = 0) :
    ∃! u : ℤ → ℂ, (u 0 = 0) ∧
      (∀ k, rotationDivisor α k * u k = f k) ∧
      (∀ k : ℤ, k ≠ 0 → ‖u k‖ ≤ ‖f k‖ / (4 * (γ / (k.natAbs : ℝ) ^ τ))) := by
  have hpos (k : ℤ) (hk : k ≠ 0) : 0 < 4 * (γ / (k.natAbs : ℝ) ^ τ) := by
    have hnat : 0 < k.natAbs := by omega
    positivity
  have hne (k : ℤ) (hk : k ≠ 0) : rotationDivisor α k ≠ 0 :=
    norm_pos_iff.mp ((hpos k hk).trans_le (diophantine_signed_divisor hα hk))
  let u := fun k => f k / rotationDivisor α k
  refine ⟨u, ⟨by simp [u, hzero], ?_, ?_⟩, ?_⟩
  · intro k
    by_cases hk : k = 0
    · simp [hk, u, hzero]
    · dsimp [u]
      field_simp [hne k hk]
  · intro k hk
    change ‖f k / rotationDivisor α k‖ ≤ _
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (hpos k hk) (diophantine_signed_divisor hα hk)
  · intro v hv
    funext k
    by_cases hk : k = 0
    · simp [hk, hv.1, u, hzero]
    · apply (eq_div_iff (hne k hk)).2
      simpa only [mul_comm] using hv.2.1 k

#print axioms isClosed_diophantineAngles
#print axioms diophantineAngles_positive_volume
#print axioms irrational_of_mem_diophantineAngles
#print axioms diophantine_rotation_divisor
#print axioms diophantine_signed_divisor
#print axioms zero_mean_rotation_mode_solve

end
end BasinCrisis
